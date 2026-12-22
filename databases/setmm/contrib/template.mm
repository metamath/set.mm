$[ set-full.mm $]

$( Template for contrib files: copy it, then replace everything below the
   include.  See README.md in this folder. $)

$( Typesetting for the new symbols of this file.  Omit this comment if there
   are none. $)
$( $t
htmldef "TmplCls" as "TmplCls";
  althtmldef "TmplCls" as "TmplCls";
  latexdef "TmplCls" as "\mathrm{TmplCls}";
$)

  $c TmplCls $.

  $( Extend class notation with the template class. $)
  ctmplcls $a class TmplCls $.

  $( Define the template class.  (Contributed by MMXED, 22-Dec-2026.) $)
  df-tmplcls $a |- TmplCls = (/) $.

  $( The template class is a set.  (Contributed by MMXED, 22-Dec-2026.) $)
  tmplclsex $p |- TmplCls e. _V $=
    ( ctmplcls c0 cvv df-tmplcls 0ex eqeltri ) ABCDEF $.
