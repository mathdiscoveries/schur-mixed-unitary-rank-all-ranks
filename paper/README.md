# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic verification script for `schur-mixed-unitary-rank-all-ranks`. | Sections 1, 6, 8 | 1 s |
| `paper/figures/make_architecture.py` | Generate Section 1 Proof Architecture schematic. | not named in the text | 2 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide hero banner for `schur-mixed-unitary-rank-all-ranks`. | not named in the text | 2 s |
| `paper/figures/make_r4_layers.py` | Generate Section 6 figure: 3-layer dimension stack and r = 4 polygon comparison. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-28-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `26368a140aa55a54d31d1c5bd8740d4b9c594df6e77b43304cc13b83124defa4`; of this copy: `f6f05770455849a97c3eef0a60287c7933b4580a3bd4f159322ca570448d8294`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
