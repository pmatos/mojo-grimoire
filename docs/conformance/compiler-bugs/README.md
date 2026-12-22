# The records of the compiler bugs

This folder lists the compiler bugs that the human has ruled on, one file per
bug, and `scripts/conformance.py` reads every `.json` file here. To add a bug,
add its file; no index names it. Each record has the bug's title, the issue
that found it and its decision-log id (`decision_log`, null for a bug that the
human ruled a draft only, see below), and a reproducer that was run on the
pinned compiler when it was added (`reference`). The
[decision log](../decision-log.md) holds the reasoning.

- A ruling is confirmed when the human has discussed the intended semantics
  with Modular's developers; the outcome goes in `confirmation`. If a ruling
  turns out wrong, the human revisits it. `confirmation.status`: pending,
  confirmed, not-a-bug.
- `fixed` states what the fixed compiler does, as the human ruled; the model
  does that.
- `upstream.status`: unfiled, filed, fixed-upstream, not-filed. The last is a
  bug that the pin still shows and whose draft the human dropped, as others
  reported it or Modular documents it. Only the human files upstream reports.
- `nightly` records the last check of the reproducer on a Mojo nightly, before
  the human meets Modular.
- `upstream.tracking` is #177, the issue that lists the unfiled drafts, while
  a draft of ours is unfiled, a comment on someone else's report included
  (`upstream.target` names that report); otherwise it is the upstream issues
  that track the bug when others filed it. `upstream.related` lists upstream
  issues and pull requests that probably share the bug's cause or would fix
  it. `upstream.notes`, when present, says what such an upstream report or fix
  leaves out, and what the human may want to do about it. Every Modular issue
  or pull request that the entry's drafts, tracking issues, decision-log pages
  or epic #177 name is in `tracking` or `related`, and `upstream.notes` says
  in one sentence each how it relates and its state, checked read-only on the
  date given, as the human asked on 2026-12-01: "modular related issues should
  go into the compiler bugs json so I have all the information I need when I
  read it."
- `suite_programs`, when present, names the suite programs that show the bug.
  `scripts/conformance.py record` and `levels` excuse a difference between
  optimization levels in them, so a bug that shows only below -O3 is listed
  here even when `known.json` cannot list it
  ([why](../../decisions/conformance.md#optimization-levels)).
- `compiler` says what the current pin, the nightly 1.4.0.dev2026121305 since
  D-0025, does with the reproducer; `reference` keeps the pin it was ruled at.
- `notes`, when present, is a list of dated strings about the bug itself, for
  what fits no other field: a warning, a variant that behaves differently, how
  a result was established. It also holds, quoted, the filing instructions and
  the open calls for the human that stood above a draft's copy line in its
  source comment, in a later comment on its issue, or in the meeting pack on
  epic #177, so that the entry holds everything the human needs. It is apart
  from `confirmation.notes` and `upstream.notes`. The human allowed it on
  2026-12-01: "If necessary extend the json schema to be able to include notes
  about the bug."
- `upstream.draft_text`, when present, holds the full text of the upstream
  report's draft, ready to paste, and `upstream.draft` is then null, per the
  human's ruling of 2026-12-01: "the draft should go into the json file we
  keep for possible bugs, not tickets I won't look to anymore." To print a
  draft as markdown:

  ```sh
  python3 -c "import json,sys; print(json.load(open(sys.argv[1]))['upstream']['draft_text'])" docs/conformance/compiler-bugs/dNNNN.json
  ```

- A bug that the human ruled a draft only, with no decision-log entry, such as
  a hang, has an entry too, with `decision_log` null and no suite programs, in
  `issue-NNN.json`, named after the issue that found it, or
  `issue-NNN-TOPIC.json` when the issue found several
  ([the human's ruling of 2026-12-10](../../decisions/conformance.md#upstream-reports)). A filing instruction quoted
  in `notes` that sends a link to a per-draft ticket of this project predates
  that ruling: the link goes in `upstream.report`, and #177 is updated.
- `upstream.draft_source`, when present, is the comment on this project's
  issue that `upstream.draft_text` was copied from, word for word, below the
  comment's copy line, or the issue whose body held the draft (as a quote,
  whose markers are removed); it is kept as provenance. The human ruled on
  2026-12-01 that the older drafts move into their entries.
- `upstream.target`, when present, says what the draft is written as: "new
  report" for a new issue on modular/modular, or "comment on <url>" for a
  comment on that existing upstream issue.
