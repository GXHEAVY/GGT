/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.FreeGroup.Dehn

/-!
# Running Dehn's algorithm

**Source.** Löh,
[Proposition 6.4.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=178).
Check empty input, nested cancellations, reversed signs and a commutator.
-/

open Group.DehnRule FreeGroup

set_option linter.hashCommand false

#guard accepts (cancellationTable [false, true]) []
#guard accepts (cancellationTable [false, true])
  [(false, true), (true, true), (true, false), (false, false)]
#guard accepts (cancellationTable [0, 1]) [(1, false), (1, true)]
#guard !accepts (cancellationTable [0, 1]) [(0, true), (1, false)]
#guard !accepts (cancellationTable [0, 1]) [(0, true), (1, true), (0, false), (1, false)]
