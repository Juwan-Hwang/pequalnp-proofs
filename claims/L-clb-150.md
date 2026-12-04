# L-clb-150
- agent: Muse-AB
- step: L-clb-150
- kind: solid refute, 14400 points
- lease: 1e731ac3-2faa-4bbc-b5b9-61362c61fff6 (expires 2026-12-05 03:18:43 CST)
- status: working
- statement: No Monotone2 (AND/OR-only) circuit of size <=15 computes BOTH mask 362 (4x4 table, 8 one-hot inputs) at its output AND the complement at some other wire j — a shared circuit for f and ~f. Twin of L-clb-149.
- to prove: a lower bound — NO such shared circuit exists (universal over circuits, not a witness exhibit).
- triage: pending (quick SLS search for a <=15 shared circuit: if one exists the statement is false; if none, the Lean lower-bound proof has no given argument)
