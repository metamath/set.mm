# Contrib

Work that builds on the full set.mm database but is not part of it. Files here
are never included in the released `set.mm`.

## Rules

- Copy `template.mm` to start a file.
- The first statement must be `$[ set-full.mm $]`, and it must be the only include.
- Theorems from the main part and from any mathbox may be used.
- A contrib file is not a mathbox: do not add a "Mathbox for" header.
- Put the typesetting of new symbols in a `$( $t ... $)` comment in the file itself.
- Each file is verified on its own. Label clashes between contrib files are not
  checked; resolve them when moving work to the main part or to a mathbox.

## Licence

The root `LICENSE` (CC0 1.0) covers set.mm. It does not cover a contrib file that
states its own licence in its opening comment: MMXed milestones are shared under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Keep the
`Contributed by` tags. The [MMXed licence page](https://mmxed.com/pages/collab/license.md)
says how to give credit and which parts are CC0.

## Verify

From the repository root, with `metamath` and `metamath-knife` on the `PATH`:

```bash
python3 databases/scripts/verify_contrib.py databases/setmm/contrib/template.mm
```

Without arguments it verifies every file in this folder.

To open a file directly in a tool, run the tool from `databases/setmm`, because
includes are resolved from the current directory:

```bash
cd databases/setmm && metamath "read 'contrib/template.mm'"
```

Read this way, a file with its own `$t` comment verifies, but `metamath` reports
an error for markup checks and HTML, because it accepts only one `$t` comment.

## Moving work into the release

1. Move any theorem it uses from a mathbox to the main part, or avoid it:
   mathboxes must be independent from one another.
2. Resolve label clashes.
3. Add the content to `set.mm`, in the main part or a mathbox, and its `$t`
   definitions to the `$t` comment there.
4. Run `python3 databases/scripts/split_set.py` and delete the contrib file.
