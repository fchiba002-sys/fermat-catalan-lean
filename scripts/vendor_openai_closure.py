#!/usr/bin/env python3
"""Copy OpenAI's abc import closure into this workspace, exactly as in the verification run.

This repository does not redistribute OpenAI's Lean files. To rebuild the workspace in which Comparator
accepted the Fermat-Catalan solution, fetch github.com/openai/math at commit
    0a7d702ba75db81ba09de7600adeefcd637588c1
(only the lean/ directory is needed), then run

    python3 scripts/vendor_openai_closure.py <path-to-checkout>/lean .

The script
  1. checks the SHA-256 of eleven pinned files of the checkout (the table used in the verification run);
  2. computes the import closure of the four targets used in the verification run
         OAI.NumberTheory.ABC.Main, OAI.NumberTheory.ABC.Effective.Main,
         ComparatorChallenges.ClassicalABC, ComparatorChallenges.EffectiveABC
     following only modules whose name starts with OAI or ComparatorChallenges (the closure logic is the
     one used in the verification run);
  3. checks that the closure has 587 files and that its content hash (SHA-256 over the sorted list of
     "<posix path>", a NUL byte, "<raw SHA-256 digest of the file>") is 227838df...2933, the value recorded in the
     verification run;
  4. copies the 587 files into the destination, keeping their relative paths. It refuses to overwrite an
     existing file whose bytes differ (so the three Fermat-Catalan files in ComparatorChallenges/ are safe).

Only the Python standard library is used. Nothing is executed from the checkout.
Options --expected-files / --expected-hash / --skip-pin-check exist only for testing on a mock tree.
"""
import argparse
import hashlib
import os
import re
import shutil
import sys

TARGETS = ["OAI.NumberTheory.ABC.Main", "OAI.NumberTheory.ABC.Effective.Main",
           "ComparatorChallenges.ClassicalABC", "ComparatorChallenges.EffectiveABC"]
IMPORT_RE = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)", re.M)
EXPECTED_FILES = 587
EXPECTED_HASH = "227838df68bed62bf0a0198139e1c99f8c057ebb221927887e3c418471122933"
# SHA-256 of eleven files of openai/math @ 0a7d702 (paths relative to lean/), as checked in the verification run.
PINNED = {
    "ComparatorChallenges/ClassicalABC.lean": "2ce60a2cf1345c89ca95999580db5c51f149a0a5d46548a303efc8de1204b27c",
    "ComparatorChallenges/ClassicalABC.json": "59bacc5642193a2abde6fefb4cacf29a8765e7b372ea0dd62ec85b7068d342da",
    "ComparatorChallenges/EffectiveABC.lean": "6a2d2b454bceeb687029a981fb7bbbaa9acbdcc2249794799e371364b87cdc87",
    "ComparatorChallenges/EffectiveABC.json": "bf768fbeb1c9c0fda74536297f1a0e558846670a114186c94723879f2e8d7ab2",
    "docs/383.md": "efd54b3d954716cce5e3d9d98b8c755f35125f9f3f8de86f54cc1289140f31ea",
    "OAI/NumberTheory/ABC/Main.lean": "0a3ea6207427faa73d7a11b4b4a56e72d818c62336975290b7a1f26b3c25926b",
    "OAI/NumberTheory/ABC/Basic.lean": "a5954693027ba9fe7d0419c87618cafaaeaf83721fce8975d7bb2d95e34ed80e",
    "OAI/NumberTheory/ABC/Effective/Main.lean": "f96b17afb1865ee2e3dc53ae407da2210eaba88586c6366625cbc790be47958c",
    "OAI/NumberTheory/ABC/Effective/Statement.lean": "c34ba19ba6b70ac92102301db49328c99201b84ed65722fdbed7732a3f7ec9eb",
    "formalization.yaml": "9b2644c01abfefa84cddd10d2b63edcd69b58ea395ed3736987a4c07e9f337ed",
    "lean-toolchain": "d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b",
}


def sha_file(path: str) -> str:
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def closure(root: str) -> list:
    seen, stack = set(), list(TARGETS)
    while stack:
        m = stack.pop()
        if m in seen or not m.startswith(("OAI", "ComparatorChallenges")):
            continue
        p = os.path.join(root, *m.split(".")) + ".lean"
        if not os.path.exists(p):
            continue
        seen.add(m)
        with open(p, encoding="utf-8") as f:
            stack += IMPORT_RE.findall(f.read())
    return sorted("/".join(m.split(".")) + ".lean" for m in seen)


def content_hash(root: str, rels: list) -> str:
    h = hashlib.sha256()
    for rel in sorted(rels):
        with open(os.path.join(root, *rel.split("/")), "rb") as f:
            h.update(rel.encode() + b"\0" + hashlib.sha256(f.read()).digest())
    return h.hexdigest()


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("lean_dir", help="the lean/ directory of an openai/math checkout at 0a7d702")
    ap.add_argument("dest", help="destination workspace root (this repository's root)")
    ap.add_argument("--expected-files", type=int, default=EXPECTED_FILES)
    ap.add_argument("--expected-hash", default=EXPECTED_HASH)
    ap.add_argument("--skip-pin-check", action="store_true", help="testing only")
    a = ap.parse_args()

    if not a.skip_pin_check:
        bad = [rel for rel, want in PINNED.items()
               if not os.path.isfile(os.path.join(a.lean_dir, *rel.split("/")))
               or sha_file(os.path.join(a.lean_dir, *rel.split("/"))) != want]
        if bad:
            print("pinned-file check FAILED for:", *bad, sep="\n  ")
            return 2
        print(f"pinned-file check: {len(PINNED)}/{len(PINNED)} match")

    rels = closure(a.lean_dir)
    ch = content_hash(a.lean_dir, rels)
    print(f"closure: {len(rels)} files, content hash {ch}")
    if len(rels) != a.expected_files or ch != a.expected_hash:
        print(f"closure check FAILED (expected {a.expected_files} files, hash {a.expected_hash})")
        return 3

    copied = same = 0
    for rel in rels:
        src = os.path.join(a.lean_dir, *rel.split("/"))
        dst = os.path.join(a.dest, *rel.split("/"))
        if os.path.exists(dst):
            if sha_file(dst) != sha_file(src):
                print("refusing to overwrite a different existing file:", rel)
                return 4
            same += 1
            continue
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copyfile(src, dst)
        copied += 1
    print(f"copied {copied} files, {same} already present and identical; destination content hash "
          f"{content_hash(a.dest, rels)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
