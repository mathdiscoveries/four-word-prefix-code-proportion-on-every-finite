# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Numerical examples, finite cross-checks and Tables 1 and 3. | Sections 1, 8, 10 | 8 s |
| `paper/figures/make_hero.py` | Draw the hero figure: how the three-word values f_b approach the infimum. | Section 10 | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib.

These files belong to the edition 2026-12-29-v9 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `d32eb5382702663b3f731d521aff3845ddf8c6877d7b1efd27bcd8479e405d92`; of this copy: `d2f35d7f9a189886805f5a2659006ca3446bea166c3d98b16ae01f5387f85ffd`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `68bf9b45967f344acbf47daaec1d8c6c6c65f11baa08b6c6246747e24f972719`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
