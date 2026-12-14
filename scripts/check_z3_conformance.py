"""Cross-check moonsmt against Z3 on a multi-theory SMT-LIB v2.6 corpus."""
import argparse
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--z3", default="z3")
    args = ap.parse_args()

    res = subprocess.run(
        ["moon", "run", "src/cmd/z3diff", "--target", "native"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    )
    lines = [l for l in res.stdout.splitlines() if "\t" in l]
    assert lines, f"no cases emitted: {res.stdout}"
    mismatches = 0
    for line in lines:
        name, mine, script = line.split("\t", 2)
        z3_res = subprocess.run(
            [args.z3, "-in", "-smt2"],
            input=script + "\n",
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
        )
        theirs = z3_res.stdout.strip().splitlines()[-1].strip()
        if mine != theirs or mine not in ("sat", "unsat"):
            print(f"MISMATCH {name}: moonsmt={mine!r} z3={theirs!r}")
            mismatches += 1
        else:
            print(f"OK {name}: {mine}")
    if mismatches:
        sys.exit(1)
    print(f"All {len(lines)} SMT-LIB v2.6 cases match Z3.")


if __name__ == "__main__":
    main()
