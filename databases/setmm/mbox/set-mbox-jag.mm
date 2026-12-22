$[ set-main.mm $]
$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Mathbox for Jorge Agra
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Exterior-angle theorem and AAS congruence
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

$( Exterior-angle theorem and AAS congruence in Tarski geometry.

   The main results are the exterior-angle theorem ~ tgexta and the AAS
   triangle congruence criterion ~ tgaas .  The sections below, in order:
   consequences of triangle non-collinearity; congruence of degenerate angles
   and in-angle transport across an angle congruence; angle order ( ` leA ` )
   and its behavior under congruence; the exterior-angle theorem; and the AAS
   assembly.

   set.mm has no strict angle order, so "strictly less than" is expressed as
   ` leA ` together with the negation of ` cgrA ` . $)


$( Consequences of triangle non-collinearity: vertex inequalities, the
   dimension condition, and non-collinearity transported across an angle
   congruence. $)

  ${
    tgacne.p $e |- P = ( Base ` G ) $.
    tgacne.i $e |- I = ( Itv ` G ) $.
    tgacne.l $e |- L = ( LineG ` G ) $.
    tgacne.g $e |- ( ph -> G e. TarskiG ) $.
    tgacne.a $e |- ( ph -> A e. P ) $.
    tgacne.b $e |- ( ph -> B e. P ) $.
    tgacne.c $e |- ( ph -> C e. P ) $.
    tgacne.ncol $e |- ( ph -> -. ( C e. ( A L B ) \/ A = B ) ) $.
    $( Non-collinearity of triangle ` A B C ` implies distinct vertices ` A `
       and ` C ` .  (Contributed by JAG, 12-Aug-2026.) $)
    tgacne $p |- ( ph -> A =/= C ) $=
      ( ncolrot1 ncolcom ncolne1 ) AEFGHBDCIJKLMONAEFGHCDBIKJLNOMAEFGHBCDIKJLMN
      OPQRS $.
  $}

  ${
    tgbcne.p $e |- P = ( Base ` G ) $.
    tgbcne.i $e |- I = ( Itv ` G ) $.
    tgbcne.l $e |- L = ( LineG ` G ) $.
    tgbcne.g $e |- ( ph -> G e. TarskiG ) $.
    tgbcne.a $e |- ( ph -> A e. P ) $.
    tgbcne.b $e |- ( ph -> B e. P ) $.
    tgbcne.c $e |- ( ph -> C e. P ) $.
    tgbcne.ncol $e |- ( ph -> -. ( C e. ( A L B ) \/ A = B ) ) $.
    $( Non-collinearity of triangle ` A B C ` implies distinct vertices ` B `
       and ` C ` .  (Contributed by JAG, 12-Aug-2026.) $)
    tgbcne $p |- ( ph -> B =/= C ) $=
      ( ncolrot2 ncolne1 ) AEFGHCDBIJKLNOMAEFGHBCDIKJLMNOPQR $.
  $}


$( The remaining degenerate-angle congruence constructor.  Every
   existing theorem concluding ` cgrA ` either copies an angle onto a
   non-collinear frame ( ~ acopy , ~ trgcopy ), moves along a ray from an
   angle already in hand ( ~ cgrahl1 , ~ cgrahl2 ), or is reflexivity,
   symmetry or transitivity.  Nothing builds a congruence between two
   null angles out of their degeneracy alone, which is what the null
   branch of in-angle transport needs; the flat-angle counterpart is
   ~ flatcgra . $)

  ${
    $d x ph $.  $d x A $.  $d x B $.  $d x C $.  $d x D $.  $d x E $.
    $d x F $.  $d x G $.  $d x P $.  $d x I $.  $d x K $.  $d x .- $.
    $d y ph $.  $d y A $.  $d y B $.  $d y C $.  $d y D $.  $d y E $.
    $d y F $.  $d y G $.  $d y P $.  $d y I $.  $d y K $.  $d y .- $.
    $d x y $.
    cgrahlb.p $e |- P = ( Base ` G ) $.
    cgrahlb.i $e |- I = ( Itv ` G ) $.
    cgrahlb.k $e |- K = ( hlG ` G ) $.
    cgrahlb.m $e |- .- = ( dist ` G ) $.
    cgrahlb.g $e |- ( ph -> G e. TarskiG ) $.
    cgrahlb.a $e |- ( ph -> A e. P ) $.
    cgrahlb.b $e |- ( ph -> B e. P ) $.
    cgrahlb.c $e |- ( ph -> C e. P ) $.
    cgrahlb.d $e |- ( ph -> D e. P ) $.
    cgrahlb.e $e |- ( ph -> E e. P ) $.
    cgrahlb.f $e |- ( ph -> F e. P ) $.
    cgrahlb.1 $e |- ( ph -> A ( K ` B ) C ) $.
    cgrahlb.2 $e |- ( ph -> D ( K ` E ) F ) $.
    $( Two null angles are congruent: if ` A ` and ` C ` lie on one half-line
       from ` B ` , and ` D ` and ` F ` on one half-line from ` E ` , then
       angle ` <" A B C "> ` is congruent to ` <" D E F "> ` .  This is GeoCoq
       l11__21__b ; set.mm has only the converse, ~ cgrahl (GeoCoq
       l11__21__a ).  Proved by copying both arms onto the target rays with
       ~ hlcgrex and closing the third side by segment subtraction
       ( ~ tgcgrsub2 ), so it needs no non-collinear frame.  (Contributed by
       JAG, 12-Aug-2026.) $)
    cgrahlb $p |- ( ph -> <" A B C "> ( cgrA ` G ) <" D E F "> ) $=
      ( vx vy cv cfv wbr co wceq wa cs3 ccgra cstrkg simplll syl simpllr simplr
      wcel ccgrg eqid simpr simpld simprd eqcomd tgcgrcomlr cleg wo ishlg mpbid
      wne simp3d hltr hlcomd tgcgrsub2 trgcgr iscgrad wrex hlne1 necomd hlcgrex
      w3a hlne2 jca reeanv sylibr r19.29vva ) AUFUHZEGKUIZUJZGWJLUKZCBLUKZULZUM
      ZUGUHZHWKUJZGWQLUKZCDLUKZULZUMZUMZBCDUNEGHUNIUOUIUJUFUGFFAWJFVAZUMZWQFVAZ
      UMZXCUMZBCDEFGHIJKWJWQMNOXHAIUPVAAXDXFXCUQZQURZXHABFVAXIRURZXHACFVAXISURZ
      XHADFVAXITURZXHAEFVAXIUAURZXHAGFVAXIUBURZXHAHFVAXIUCURZAXDXFXCUSZXEXFXCUT
      ZXHBCDWJFIVBUIZGWQILMPXSVCXJXKXLXMXQXOXRXHCBGWJFIJLMPNXJXLXKXOXQXHWMWNXHW
      LWOXHWPXBXGXCVDZVEZVFVGZVHXHWSWTXHWRXAXHWPXBXTVFZVFVGZXHBDWJWQFIJLMPNXJXK
      XMXQXRXHCBDGFWJWQIJIVIUIZLMPNYEVCXJXLXKXMXOXOXQXRXHBCVMZDCVMZBCDJUKVADCBJ
      UKVAVJZXHBDCKUIUJZYFYGYHWDXHAYIXIUDURXHBDCFIJKUPMNOXKXMXLXJVKVLVNXHWJGVMZ
      WQGVMZWJGWQJUKVAWQGWJJUKVAVJZXHWJWQWKUJYJYKYLWDXHWJHWQGFIJKMNOXQXPXRXJXOX
      HWJEHGFIJKMNOXQXNXPXJXOXHWLWOYAVEZXHAEHWKUJXIUEURVOXHWQHGFIJKUPMNOXRXPXOX
      JXHWRXAYCVEZVPVOXHWJWQGFIJKUPMNOXQXRXOXJVKVLVNYBYDVQVHVRYMYNVSAWPUFFVTZXB
      UGFVTZUMXCUGFVTUFFVTAYOYPAUFGCBEFIJKLMNOUBSRQUAPAEHGFIJKUPMNOUAUCUBQUEWAA
      BCABDCFIJKUPMNORTSQUDWAWBWCAUGGCDHFIJKLMNOUBSTQUCPAEHGFIJKUPMNOUAUCUBQUEW
      EADCABDCFIJKUPMNORTSQUDWEWBWCWFWPXBUFUGFFWGWHWI $.
  $}

  ${
    $d x ph $.  $d x P $.  $d x I $.  $d x K $.  $d x G $.  $d x D $.
    $d x E $.  $d x F $.  $d x W $.  $d x .- $.
    inagbtwn.p $e |- P = ( Base ` G ) $.
    inagbtwn.i $e |- I = ( Itv ` G ) $.
    inagbtwn.k $e |- K = ( hlG ` G ) $.
    inagbtwn.g $e |- ( ph -> G e. TarskiG ) $.
    inagbtwn.d $e |- ( ph -> D e. P ) $.
    inagbtwn.e $e |- ( ph -> E e. P ) $.
    inagbtwn.f $e |- ( ph -> F e. P ) $.
    inagbtwn.w $e |- ( ph -> W e. P ) $.
    inagbtwn.in $e |- ( ph -> W ( inA ` G ) <" D E F "> ) $.
    inagbtwn.1 $e |- ( ph -> E e. ( D I W ) ) $.
    $( A flat sub-angle forces the containing angle flat: if ` W ` is inside
       angle ` <" D E F "> ` and ` E ` lies between ` D ` and ` W ` , then
       ` E ` lies between ` D ` and ` F ` .  This is GeoCoq
       bet__in__angle__bet.  Proved by unfolding ~ isinag and following its
       segment point.  (Contributed by JAG, 12-Aug-2026.) $)
    inagbtwn $p |- ( ph -> E e. ( D I F ) ) $=
      ( syl vx cv co wcel wceq cfv wbr wo wa simpl simpr simpld eleq1d cds eqid
      mpbid cstrkg simpll simplr tgbtwnintr tgbtwncom wne w3a ishlg tgbtwnouttr
      simp2d necomd simp3d mpjaodan tgbtwnexch simprd wrex cinag isinag r19.29a
      cs3 ) AUAUBZBEGUCZUDZVQDUEZVQIDHUFUGZUHZUIZDVRUDZUACAVQCUDZUIZWCUIZVTWDWA
      WGVTUIZVSWDWHWGVSWGVTUJWGVSWBWFWCUKZULZTWHVQDVRWGVTUKUMUPWGWAUIZBDVQECFGF
      UNUFZJWLUOZKWKWGFUQUDZWGWAUJZWGAWNAWEWCURZMTTZWKWGBCUDZWOWGAWRWPNTTZWKWGD
      CUDZWOWGAWTWPOTTZWKWGWEWOAWEWCUSTZWKWGECUDZWOWGAXCWPPTTWKVQDIGUCUDZDBVQGU
      CUDIDVQGUCUDZWKXDUIZVQDBCFGWLJWMKXFWKWNWKXDUJZWQTZXFWKWEXGXBTZXFWKWTXGXAT
      ZXFWKWRXGWSTZXFVQDBICFGWLJWMKXHXIXJXKXFWKICUDZXGWKWGXLWOWGAXLWPQTTZTWKXDU
      KXFWKDBIGUCUDZXGWKWGXNWOWGAXNWPSTTZTUTVAWKXEUIZBDIVQCFGWLJWMKXPWKWNWKXEUJ
      ZWQTXPWKWRXQWSTXPWKWTXQXATXPWKXLXQXMTXPWKWEXQXBTXPWKDIVBXQWKIDWKVQDVBZIDV
      BZXDXEUHZWKWAXRXSXTVCWGWAUKWKVQIDCFGHUQJKLXBXMXAWQVDUPZVFVGTXPWKXNXQXOTWK
      XEUKVEWKXRXSXTYAVHVIWKWGVSWOWJTVJWGVSWBWIVKVIABDVBEDVBXSVCZWCUACVLZAIBDEV
      PFVMUFUGYBYCUIRAUABDECFGHUQIJKLQNOPMVNUPVKVO $.
  $}

  ${
    $d v ph $.  $d v P $.  $d v I $.  $d v K $.  $d v G $.  $d v D $.
    $d v E $.  $d v F $.  $d v W $.  $d v X $.  $d v Y $.  $d v Z $.
    inagcgrasubhl.p $e |- P = ( Base ` G ) $.
    inagcgrasubhl.i $e |- I = ( Itv ` G ) $.
    inagcgrasubhl.k $e |- K = ( hlG ` G ) $.
    inagcgrasubhl.g $e |- ( ph -> G e. TarskiG ) $.
    inagcgrasubhl.d $e |- ( ph -> D e. P ) $.
    inagcgrasubhl.e $e |- ( ph -> E e. P ) $.
    inagcgrasubhl.f $e |- ( ph -> F e. P ) $.
    inagcgrasubhl.w $e |- ( ph -> W e. P ) $.
    inagcgrasubhl.x $e |- ( ph -> X e. P ) $.
    inagcgrasubhl.y $e |- ( ph -> Y e. P ) $.
    inagcgrasubhl.z $e |- ( ph -> Z e. P ) $.
    inagcgrasubhl.cgb $e |- ( ph -> <" D E F "> ( cgrA ` G ) <" X Y Z "> ) $.
    inagcgrasubhl.1 $e |- ( ph -> D ( K ` E ) W ) $.
    $( In-angle transport, degenerate branch (i): the sub-angle ` <" D E W "> `
       is **null**, ` W ` lying on ray ` E D ` .  The witness is not
       constructed -- it is ` X ` , the target's own first arm -- and ~ cgrahlb
       supplies the copied angle from the two ray degeneracies.  No GeoCoq
       counterpart:  GeoCoq's branch only locates a witness supplied by its
       universal statement.  (Contributed by JAG, 12-Aug-2026.) $)
    inagcgrasubhl $p |- ( ph -> E. v e. P ( v ( inA ` G ) <" X Y Z "> /\
        <" D E W "> ( cgrA ` G ) <" X Y v "> ) ) $=
      ( cv cs3 cinag cfv wbr ccgra wceq simpr breq1d eqidd s3eqd breq2d anbi12d
      wa cstrkg cgrane3 necomd cgrane4 cds eqid tgbtwntriv1 isinagd cgrahlb jca
      hlid olcd rspcedvd ) ABUGZKLMUHZGUIUJZUKZCEJUHZKLVNUHZGULUJZUKZUTKVOVPUKZ
      VRKLKUHZVTUKZUTBKDUBAVNKUMZUTZVQWBWAWDWFVNKVOVPAWEUNZUOWFVSWCVRVTWFKLVNKK
      LWFKUPWFLUPWGUQURUSAWBWDAKLMDGHIVAKKNOPUBUBUCUDQUBALKACEFKDLMGHINOPQRSTUB
      UCUDUEVBVCZALMACEFKDLMGHINOPQRSTUBUCUDUEVDVCWHAKMDGHGVEUJZNWIVFZOQUBUDVGA
      KKLIUJUKKLUMAKKLDGHINOPUBUBUCQWHVKZVLVHACEJKDLKGHIWINOPWJQRSUAUBUCUBUFWKV
      IVJVM $.
  $}

  ${
    $d v ph $.  $d v P $.  $d v I $.  $d v K $.  $d v G $.  $d v D $.
    $d v E $.  $d v F $.  $d v W $.  $d v X $.  $d v Y $.  $d v Z $.
    inagcgrasubbtwn.p $e |- P = ( Base ` G ) $.
    inagcgrasubbtwn.i $e |- I = ( Itv ` G ) $.
    inagcgrasubbtwn.k $e |- K = ( hlG ` G ) $.
    inagcgrasubbtwn.g $e |- ( ph -> G e. TarskiG ) $.
    inagcgrasubbtwn.d $e |- ( ph -> D e. P ) $.
    inagcgrasubbtwn.e $e |- ( ph -> E e. P ) $.
    inagcgrasubbtwn.f $e |- ( ph -> F e. P ) $.
    inagcgrasubbtwn.w $e |- ( ph -> W e. P ) $.
    inagcgrasubbtwn.x $e |- ( ph -> X e. P ) $.
    inagcgrasubbtwn.y $e |- ( ph -> Y e. P ) $.
    inagcgrasubbtwn.z $e |- ( ph -> Z e. P ) $.
    inagcgrasubbtwn.in $e |- ( ph -> W ( inA ` G ) <" D E F "> ) $.
    inagcgrasubbtwn.cgb $e |- ( ph -> <" D E F "> ( cgrA ` G ) <" X Y Z "> ) $.
    inagcgrasubbtwn.1 $e |- ( ph -> E e. ( D I W ) ) $.
    $( In-angle transport, degenerate branch (ii): the sub-angle
       ` <" D E W "> ` is **flat**, ` E ` lying between ` D ` and ` W ` .  The
       witness is built beyond ` Y ` on the ray opposite ` Y X ` with
       ~ axtgsegcon , and ~ flatcgra supplies the copied angle from the two
       betweennesses.  The in-angle conjunct goes through ~ inagbtwn , which
       carries the flatness up to the containing angle, then ~ cgrabtwn across
       the congruence and ~ isinagd on the target.  (Contributed by JAG,
       12-Aug-2026.) $)
    inagcgrasubbtwn $p |- ( ph -> E. v e. P ( v ( inA ` G ) <" X Y Z "> /\
        <" D E W "> ( cgrA ` G ) <" X Y v "> ) ) $=
      ( cv co wcel cds cfv wceq wa cs3 cinag wbr ccgra cstrkg simplr simpll syl
      wne cgrane3 necomd cgrane4 simpr simprd eqcomd tgcgrneq inagbtwn cgrabtwn
      eqid eqidd orcd isinagd inagne1 inagne3 flatcgra jca axtgsegcon reximddv3
      simpld ) ALKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNBUHKLMUOGUPULUQCEJUOKLBUHUOGU
      RULUQUNBDABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNBUHKLMUOGUPULUQCEJU
      OKLBUHUOGURULUQABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNKLMDGHIUSBUHL
      NOPABUHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUTABUHDUJUNLKBUHHUIUJLBUHGUKU
      LUIKLGUKULUIUMUNUNAKDUJABUHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVAUBVBABU
      HDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNALDUJABUHDUJLKBUHHUIUJLBUHGUKUL
      UIKLGUKULUIUMUNVAUCVBABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNAMDUJAB
      UHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVAUDVBABUHDUJUNLKBUHHUIUJLBUHGUKUL
      UIKLGUKULUIUMUNUNAGUSUJABUHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVAQVBABUH
      DUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNALDUJABUHDUJLKBUHHUIUJLBUHGUKULU
      IKLGUKULUIUMUNVAUCVBABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNAKLVCABU
      HDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVAALKACEFKDLMGHINOPQRSTUBUCUDUFVDVE
      VBABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNAMLVCABUHDUJLKBUHHUIUJLBUH
      GUKULUIKLGUKULUIUMUNVAALMACEFKDLMGHINOPQRSTUBUCUDUFVFVEVBABUHDUJUNLKBUHHU
      IUJLBUHGUKULUIKLGUKULUIUMUNUNLBUHABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIU
      MUNUNKLLBUHDGHGUKULNGUKULVMOABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUN
      AGUSUJABUHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVAQVBABUHDUJUNLKBUHHUIUJLB
      UHGUKULUIKLGUKULUIUMUNUNAKDUJABUHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVAU
      BVBABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNALDUJABUHDUJLKBUHHUIUJLBU
      HGUKULUIKLGUKULUIUMUNVAUCVBABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNA
      LDUJABUHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVAUCVBABUHDUJLKBUHHUIUJLBUHG
      UKULUIKLGUKULUIUMUNUTABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNLBUHGUK
      ULUIKLGUKULUIABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNLKBUHHUIUJLBUHG
      UKULUIKLGUKULUIUMABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVGVHVIABUHDUJ
      UNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNAKLVCABUHDUJLKBUHHUIUJLBUHGUKULUIKL
      GUKULUIUMUNVAALKACEFKDLMGHINOPQRSTUBUCUDUFVDVEVBVJVEABUHDUJUNLKBUHHUIUJLB
      UHGUKULUIKLGUKULUIUMUNUNALKMHUIUJABUHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMU
      NVAACEFKDLMGHGUKULNOGUKULVMQRSTUBUCUDUFACDEFGHIJNOPQRSTUAUEUGVKVLVBABUHDU
      JUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNLLUMLBUHLIULUQABUHDUJUNLKBUHHUIUJL
      BUHGUKULUIKLGUKULUIUMUNUNLVNVOVPABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUM
      UNUNCEJKDLBUHGHGUKULNOGUKULVMABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNU
      NAGUSUJABUHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVAQVBABUHDUJUNLKBUHHUIUJL
      BUHGUKULUIKLGUKULUIUMUNUNACDUJABUHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVA
      RVBABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNAEDUJABUHDUJLKBUHHUIUJLBU
      HGUKULUIKLGUKULUIUMUNVASVBABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNAJ
      DUJABUHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVAUAVBABUHDUJUNLKBUHHUIUJLBUH
      GUKULUIKLGUKULUIUMUNUNAKDUJABUHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVAUBV
      BABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNALDUJABUHDUJLKBUHHUIUJLBUHG
      UKULUIKLGUKULUIUMUNVAUCVBABUHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUTABUHD
      UJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNAECJHUIUJABUHDUJLKBUHHUIUJLBUHGUK
      ULUIKLGUKULUIUMUNVAUGVBABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNLKBUH
      HUIUJLBUHGUKULUIKLGUKULUIUMABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVGW
      CABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNACEVCABUHDUJLKBUHHUIUJLBUHG
      UKULUIKLGUKULUIUMUNVAACEFDGHIJNOPUARSTQUEVQVBABUHDUJUNLKBUHHUIUJLBUHGUKUL
      UIKLGUKULUIUMUNUNAJEVCABUHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVAACEFDGHI
      JNOPUARSTQUEVRVBABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNAKLVCABUHDUJ
      LKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVAALKACEFKDLMGHINOPQRSTUBUCUDUFVDVEVBAB
      UHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNLBUHABUHDUJUNLKBUHHUIUJLBUHGUK
      ULUIKLGUKULUIUMUNUNKLLBUHDGHGUKULNGUKULVMOABUHDUJUNLKBUHHUIUJLBUHGUKULUIK
      LGUKULUIUMUNUNAGUSUJABUHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVAQVBABUHDUJ
      UNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNAKDUJABUHDUJLKBUHHUIUJLBUHGUKULUIKL
      GUKULUIUMUNVAUBVBABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNALDUJABUHDU
      JLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVAUCVBABUHDUJUNLKBUHHUIUJLBUHGUKULUIKL
      GUKULUIUMUNUNALDUJABUHDUJLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNVAUCVBABUHDUJL
      KBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUTABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULU
      IUMUNUNLBUHGUKULUIKLGUKULUIABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNL
      KBUHHUIUJLBUHGUKULUIKLGUKULUIUMABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMU
      NVGVHVIABUHDUJUNLKBUHHUIUJLBUHGUKULUIKLGUKULUIUMUNUNAKLVCABUHDUJLKBUHHUIU
      JLBUHGUKULUIKLGUKULUIUMUNVAALKACEFKDLMGHINOPQRSTUBUCUDUFVDVEVBVJVEVSVTABK
      LDGHGUKULKLNGUKULVMOQUBUCUBUCWAWB $.
  $}

  ${
    $d c ph $.  $d c P $.  $d c I $.  $d c K $.  $d c L $.  $d c G $.
    $d c D $.  $d c E $.  $d c F $.  $d c W $.  $d c X $.  $d c Y $.  $d c Z $.
    $d c v $.  $d v ph $.  $d v P $.  $d v I $.  $d v K $.  $d v L $.
    $d v G $.  $d v D $.  $d v E $.  $d v F $.  $d v W $.  $d v X $.  $d v Y $.
    $d v Z $.
    inagcgrabtwn.p $e |- P = ( Base ` G ) $.
    inagcgrabtwn.i $e |- I = ( Itv ` G ) $.
    inagcgrabtwn.k $e |- K = ( hlG ` G ) $.
    inagcgrabtwn.l $e |- L = ( LineG ` G ) $.
    inagcgrabtwn.g $e |- ( ph -> G e. TarskiG ) $.
    inagcgrabtwn.d $e |- ( ph -> D e. P ) $.
    inagcgrabtwn.e $e |- ( ph -> E e. P ) $.
    inagcgrabtwn.f $e |- ( ph -> F e. P ) $.
    inagcgrabtwn.w $e |- ( ph -> W e. P ) $.
    inagcgrabtwn.x $e |- ( ph -> X e. P ) $.
    inagcgrabtwn.y $e |- ( ph -> Y e. P ) $.
    inagcgrabtwn.z $e |- ( ph -> Z e. P ) $.
    inagcgrabtwn.cgb $e |- ( ph -> <" D E F "> ( cgrA ` G ) <" X Y Z "> ) $.
    inagcgrabtwn.1 $e |- ( ph -> E e. ( D I F ) ) $.
    inagcgrabtwn.2 $e |- ( ph -> -. ( W e. ( D L E ) \/ D = E ) ) $.
    $( In-angle transport, degenerate branch (iii): the containing angle is
       **flat** while the sub-angle is not.  This is the ` x = E ` disjunct of
       ~ isinag , which the non-degenerate spine cannot reach.  Unlike branches
       (i) and (ii) the copied angle must be *constructed*: the congruence
       hypothesis relates ` W ` to nothing on the target side, and ~ acopy
       needs a point off line ` X Y ` to pick a side, which the collinear ` Z `
       cannot be. ~ ncoltgdim2 takes the dimension from this branch's own
       non-collinearity and ~ tglowdim2ln produces that point.  (Contributed by
       JAG, 12-Aug-2026.) $)
    inagcgrabtwn $p |- ( ph -> E. v e. P ( v ( inA ` G ) <" X Y Z "> /\
        <" D E W "> ( cgrA ` G ) <" X Y v "> ) ) $=
      ( vc cv co wcel wn cs3 cinag cfv wbr ccgra wrex chpg cstrkg simplr simpll
      syl wne cgrane3 necomd cgrane4 simpr simpld eqid cgrabtwn wceq eqidd orcd
      wa cds isinagd wo ncolrot1 neneqd ioran sylibr acopy reximddv3 ncoltgdim2
      jca tglowdim2ln r19.29a ) AUJUKLMJULUMUNBUKLMNUOGUPUQURCEKUOLMBUKUOGUSUQU
      RVQBDUTUJDAUJUKDUMVQUJUKLMJULUMUNVQCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQ
      URVQBUKLMNUOGUPUQURCEKUOLMBUKUOGUSUQURVQBDAUJUKDUMVQUJUKLMJULUMUNVQBUKDUM
      VQCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVQBUKLMNUOGUPUQURCEKUOLMBUKUO
      GUSUQURAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMVQCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGV
      AUQUQURVQVQLMNDGHIVBBUKMOPQAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMCEKUOLMBUKUOGUS
      UQURBUKUJUKLMJULGVAUQUQURVQVCAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMVQCEKUOLMBUKU
      OGUSUQURBUKUJUKLMJULGVAUQUQURVQVQAUJUKDUMVQUJUKLMJULUMUNVQLDUMAUJUKDUMVQU
      JUKLMJULUMUNVQBUKDUMCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVDAUJUKDUMV
      QUJUKLMJULUMUNVQALDUMAUJUKDUMUJUKLMJULUMUNVDUDVEVEAUJUKDUMVQUJUKLMJULUMUN
      VQBUKDUMVQCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVQAUJUKDUMVQUJUKLMJUL
      UMUNVQMDUMAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMCEKUOLMBUKUOGUSUQURBUKUJUKLMJULG
      VAUQUQURVQVDAUJUKDUMVQUJUKLMJULUMUNVQAMDUMAUJUKDUMUJUKLMJULUMUNVDUEVEVEAU
      JUKDUMVQUJUKLMJULUMUNVQBUKDUMVQCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQ
      VQAUJUKDUMVQUJUKLMJULUMUNVQNDUMAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMCEKUOLMBUKU
      OGUSUQURBUKUJUKLMJULGVAUQUQURVQVDAUJUKDUMVQUJUKLMJULUMUNVQANDUMAUJUKDUMUJ
      UKLMJULUMUNVDUFVEVEAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMVQCEKUOLMBUKUOGUSUQURBU
      KUJUKLMJULGVAUQUQURVQVQAUJUKDUMVQUJUKLMJULUMUNVQGVBUMAUJUKDUMVQUJUKLMJULU
      MUNVQBUKDUMCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVDAUJUKDUMVQUJUKLMJU
      LUMUNVQAGVBUMAUJUKDUMUJUKLMJULUMUNVDSVEVEAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMV
      QCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVQAUJUKDUMVQUJUKLMJULUMUNVQMDU
      MAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURV
      QVDAUJUKDUMVQUJUKLMJULUMUNVQAMDUMAUJUKDUMUJUKLMJULUMUNVDUEVEVEAUJUKDUMVQU
      JUKLMJULUMUNVQBUKDUMVQCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVQAUJUKDU
      MVQUJUKLMJULUMUNVQLMVFAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMCEKUOLMBUKUOGUSUQURB
      UKUJUKLMJULGVAUQUQURVQVDAUJUKDUMVQUJUKLMJULUMUNVQALMVFAUJUKDUMUJUKLMJULUM
      UNVDAMLACEFLDMNGHIOPQSTUAUBUDUEUFUGVGVHVEVEAUJUKDUMVQUJUKLMJULUMUNVQBUKDU
      MVQCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVQAUJUKDUMVQUJUKLMJULUMUNVQN
      MVFAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQU
      RVQVDAUJUKDUMVQUJUKLMJULUMUNVQANMVFAUJUKDUMUJUKLMJULUMUNVDAMNACEFLDMNGHIO
      PQSTUAUBUDUEUFUGVIVHVEVEAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMVQCEKUOLMBUKUOGUSU
      QURBUKUJUKLMJULGVAUQUQURVQVQMBUKAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMVQCEKUOLMB
      UKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVQCEKLDMBUKGHIOPQAUJUKDUMVQUJUKLMJULUMU
      NVQBUKDUMVQCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVQAUJUKDUMVQUJUKLMJU
      LUMUNVQGVBUMAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMCEKUOLMBUKUOGUSUQURBUKUJUKLMJU
      LGVAUQUQURVQVDAUJUKDUMVQUJUKLMJULUMUNVQAGVBUMAUJUKDUMUJUKLMJULUMUNVDSVEVE
      AUJUKDUMVQUJUKLMJULUMUNVQBUKDUMVQCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQUR
      VQVQAUJUKDUMVQUJUKLMJULUMUNVQCDUMAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMCEKUOLMBU
      KUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVDAUJUKDUMVQUJUKLMJULUMUNVQACDUMAUJUKDUM
      UJUKLMJULUMUNVDTVEVEAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMVQCEKUOLMBUKUOGUSUQURB
      UKUJUKLMJULGVAUQUQURVQVQAUJUKDUMVQUJUKLMJULUMUNVQEDUMAUJUKDUMVQUJUKLMJULU
      MUNVQBUKDUMCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVDAUJUKDUMVQUJUKLMJU
      LUMUNVQAEDUMAUJUKDUMUJUKLMJULUMUNVDUAVEVEAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMV
      QCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVQAUJUKDUMVQUJUKLMJULUMUNVQKDU
      MAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURV
      QVDAUJUKDUMVQUJUKLMJULUMUNVQAKDUMAUJUKDUMUJUKLMJULUMUNVDUCVEVEAUJUKDUMVQU
      JUKLMJULUMUNVQBUKDUMVQCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVQAUJUKDU
      MVQUJUKLMJULUMUNVQLDUMAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMCEKUOLMBUKUOGUSUQURB
      UKUJUKLMJULGVAUQUQURVQVDAUJUKDUMVQUJUKLMJULUMUNVQALDUMAUJUKDUMUJUKLMJULUM
      UNVDUDVEVEAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMVQCEKUOLMBUKUOGUSUQURBUKUJUKLMJU
      LGVAUQUQURVQVQAUJUKDUMVQUJUKLMJULUMUNVQMDUMAUJUKDUMVQUJUKLMJULUMUNVQBUKDU
      MCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVDAUJUKDUMVQUJUKLMJULUMUNVQAMD
      UMAUJUKDUMUJUKLMJULUMUNVDUEVEVEAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMCEKUOLMBUKU
      OGUSUQURBUKUJUKLMJULGVAUQUQURVQVCAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMVQCEKUOLM
      BUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVQCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQ
      UQURAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMVQCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQ
      UQURVQVJVKVIVHAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMVQCEKUOLMBUKUOGUSUQURBUKUJUK
      LMJULGVAUQUQURVQVQAUJUKDUMVQUJUKLMJULUMUNVQMLNHULUMAUJUKDUMVQUJUKLMJULUMU
      NVQBUKDUMCEKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVDAUJUKDUMVQUJUKLMJULU
      MUNVQAMLNHULUMAUJUKDUMUJUKLMJULUMUNVDACEFLDMNGHGVRUQOPGVRUQVLSTUAUBUDUEUF
      UGUHVMVEVEAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMVQCEKUOLMBUKUOGUSUQURBUKUJUKLMJU
      LGVAUQUQURVQVQMMVNMBUKMIUQURAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMVQCEKUOLMBUKUO
      GUSUQURBUKUJUKLMJULGVAUQUQURVQVQMVOVPVSAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMVQC
      EKUOLMBUKUOGUSUQURBUKUJUKLMJULGVAUQUQURVQVQCEKUOLMBUKUOGUSUQURBUKUJUKLMJU
      LGVAUQUQURAUJUKDUMVQUJUKLMJULUMUNVQBUKDUMVQCEKUOLMBUKUOGUSUQURBUKUJUKLMJU
      LGVAUQUQURVQVJVKWHAUJUKDUMVQUJUKLMJULUMUNVQCEKLDBMUJUKGHJGVRUQOPGVRUQVLAU
      JUKDUMVQUJUKLMJULUMUNVQAGVBUMAUJUKDUMUJUKLMJULUMUNVDSVEAUJUKDUMVQUJUKLMJU
      LUMUNVQACDUMAUJUKDUMUJUKLMJULUMUNVDTVEAUJUKDUMVQUJUKLMJULUMUNVQAEDUMAUJUK
      DUMUJUKLMJULUMUNVDUAVEAUJUKDUMVQUJUKLMJULUMUNVQAKDUMAUJUKDUMUJUKLMJULUMUN
      VDUCVEAUJUKDUMVQUJUKLMJULUMUNVQALDUMAUJUKDUMUJUKLMJULUMUNVDUDVEAUJUKDUMVQ
      UJUKLMJULUMUNVQAMDUMAUJUKDUMUJUKLMJULUMUNVDUEVEAUJUKDUMUJUKLMJULUMUNVCRAU
      JUKDUMVQUJUKLMJULUMUNVQACEKJULUMEKVNVTUNAUJUKDUMUJUKLMJULUMUNVDADGHJCEKOR
      PSTUAUCUIWAVEAUJUKDUMVQUJUKLMJULUMUNVQDGHJLMUJUKORPAUJUKDUMVQUJUKLMJULUMU
      NVQAGVBUMAUJUKDUMUJUKLMJULUMUNVDSVEAUJUKDUMVQUJUKLMJULUMUNVQALDUMAUJUKDUM
      UJUKLMJULUMUNVDUDVEAUJUKDUMVQUJUKLMJULUMUNVQAMDUMAUJUKDUMUJUKLMJULUMUNVDU
      EVEAUJUKDUMUJUKLMJULUMUNVCAUJUKDUMVQUJUKLMJULUMUNVQUJUKLMJULUMUNLMVNUNVQU
      JUKLMJULUMLMVNVTUNAUJUKDUMVQUJUKLMJULUMUNVQUJUKLMJULUMUNLMVNUNAUJUKDUMVQU
      JUKLMJULUMUNVJAUJUKDUMVQUJUKLMJULUMUNVQLMAUJUKDUMVQUJUKLMJULUMUNVQALMVFAU
      JUKDUMUJUKLMJULUMUNVDAMLACEFLDMNGHIOPQSTUAUBUDUEUFUGVGVHVEWBWHUJUKLMJULUM
      LMVNWCWDWAWEWFALMDGHJUJOPRSADGHJCEKORPSTUAUCUIWGUDUEAMLACEFLDMNGHIOPQSTUA
      UBUDUEUFUGVGVHWIWJ $.
  $}

  ${
    $d x ph $.  $d x P $.  $d x I $.  $d x K $.  $d x G $.  $d x .- $.
    $d x A $.  $d x B $.  $d x C $.  $d x D $.  $d x E $.  $d x F $.
    $d y ph $.  $d y P $.  $d y I $.  $d y K $.  $d y G $.  $d y .- $.
    $d y A $.  $d y B $.  $d y C $.  $d y D $.  $d y E $.  $d y F $.  $d x y $.
    iscgrag.p $e |- P = ( Base ` G ) $.
    iscgrag.i $e |- I = ( Itv ` G ) $.
    iscgrag.k $e |- K = ( hlG ` G ) $.
    iscgrag.m $e |- .- = ( dist ` G ) $.
    iscgrag.g $e |- ( ph -> G e. TarskiG ) $.
    iscgrag.a $e |- ( ph -> A e. P ) $.
    iscgrag.b $e |- ( ph -> B e. P ) $.
    iscgrag.c $e |- ( ph -> C e. P ) $.
    iscgrag.d $e |- ( ph -> D e. P ) $.
    iscgrag.e $e |- ( ph -> E e. P ) $.
    iscgrag.f $e |- ( ph -> F e. P ) $.
    iscgrag.1 $e |- ( ph -> <" A B C "> ( cgrA ` G ) <" D E F "> ) $.
    $( Ray normalization: an angle congruence yields two points on the target
       rays carrying a full triangle congruence, together with the two arm
       lengths.  This is the forward direction of ~ iscgra (Schwabhauser 11.3)
       repackaged -- nothing is constructed; the distances are read off the
       ` cgrG ` with ~ cgr3simp1 and ~ cgr3simp2 .  No non-degeneracy
       hypothesis is needed or wanted: ` cgrA ` carries vertex distinctness
       intrinsically ( ~ cgrane1 through ~ cgrane4 ), and an extra hypothesis
       would obstruct the degenerate branches.  (Contributed by JAG,
       12-Aug-2026.) $)
    iscgrag $p |- ( ph -> E. x e. P E. y e. P ( ( <" A B C "> ( cgrG ` G )
        <" x E y "> /\ x ( K ` E ) D /\ y ( K ` E ) F ) /\ ( ( E .- x ) = ( B
        .- A ) /\ ( E .- y ) = ( B .- C ) ) ) ) $=
      ( cs3 cv ccgrg cfv wbr w3a wrex co wceq wa simpr cstrkg simpll simpld syl
      wcel simprd eqid simplr simp1d cgr3simp1 tgcgrcomlr cgr3simp2 ex reximdva
      eqcomd jca imp ccgra iscgra mpbid reximddv3 ) ADEFUGZBUHZICUHZUGKUIUJZUKZ
      VTGIMUJZUKZWAJWDUKZULZCHUMZWGIVTNUNZEDNUNZUOZIWANUNZEFNUNZUOZUPZUPZCHUMZB
      HAVTHVBZUPZWHWQWSWGWPCHWSWAHVBZUPZWGWPXAWGUPZWGWOXAWGUQZXBWKWNXBWJWIXBDEV
      TIHKLNORPXBAKURVBXBAWRWSWTWGUSZUTZSVAZXBADHVBXETVAZXBAEHVBXEUAVAZXBAWRXDV
      CZXBAIHVBXEUDVAZXBDEFVTHWBIWAKLNORPWBVDZXFXGXHXBAFHVBXEUBVAZXIXJWSWTWGVEZ
      XBWCWEWFXCVFZVGVHVLXBWMWLXBDEFVTHWBIWAKLNORPXKXFXGXHXLXIXJXMXNVIVLVMVMVJV
      KVNAVSGIJUGKVOUJUKWHBHUMUFABCDEFGHIJKLMOPQSTUAUBUCUDUEVPVQVR $.
  $}

  ${
    $d y ph $.  $d y P $.  $d y I $.  $d y K $.  $d y G $.  $d y .- $.
    $d y A $.  $d y B $.  $d y C $.  $d y J $.  $d y X $.  $d y E $.  $d y Z $.
    cgrgptxfr.p $e |- P = ( Base ` G ) $.
    cgrgptxfr.i $e |- I = ( Itv ` G ) $.
    cgrgptxfr.m $e |- .- = ( dist ` G ) $.
    cgrgptxfr.g $e |- ( ph -> G e. TarskiG ) $.
    cgrgptxfr.a $e |- ( ph -> A e. P ) $.
    cgrgptxfr.b $e |- ( ph -> B e. P ) $.
    cgrgptxfr.c $e |- ( ph -> C e. P ) $.
    cgrgptxfr.x $e |- ( ph -> X e. P ) $.
    cgrgptxfr.e $e |- ( ph -> E e. P ) $.
    cgrgptxfr.z $e |- ( ph -> Z e. P ) $.
    cgrgptxfr.j $e |- ( ph -> J e. P ) $.
    cgrgptxfr.1 $e |- ( ph -> <" A B C "> ( cgrG ` G ) <" X E Z "> ) $.
    cgrgptxfr.2 $e |- ( ph -> J e. ( A I C ) ) $.
    $( Transfer a segment point across a triangle congruence: given
       ` <" A B C "> cgrG <" X E Z "> ` and ` J ` between ` A ` and ` C ` , the
       corresponding point on ` ( X I Z ) ` exists, with its betweenness, its
       two distances and the sub-triangle congruence.  GeoCoq reaches this
       through l4__6 and cong2__conga__cong ; here ~ cgrg3col4 (Schwabhauser
       11.28) constructs the point with every pairwise distance and ~ tgbtwnxfr
       -- which *is* l4__6 -- supplies the image betweenness.  The ` A = C `
       case takes ~ cgrg3col4 's right disjunct, since ~ tgellng needs
       ` A =/= C ` and ` cgrA ` does not supply it.  (Contributed by JAG,
       12-Aug-2026.) $)
    cgrgptxfr $p |- ( ph -> E. y e. P ( ( y e. ( X I Z ) /\ <" A B J "> ( cgrG
        ` G ) <" X E y "> ) /\ ( ( A .- J ) = ( X .- y ) /\ ( J .- C ) = ( y .-
        Z ) ) ) ) $=
      ( cs4 cv ccgrg cfv wbr co wcel cs3 wceq eqid cstrkg simpll syl simplr w3a
      wa simpr tgcgr4 mpbid simprd simp1d simp3d tgcgrcomlr cgr3simp3 tgbtwnxfr
      trgcgr cgr3simp1 simp2d jca clng olcd wne w3o simpl 3mix1d tgellng mpbird
      wo orcd pm2.61dane cgrg3col4 reximddv3 ) ACDEJUGLGMBUHZUGHUIUJZUKZWILMIUL
      UMZCDJUNLGWIUNWJUKZVBZCJKULLWIKULUOZJEKULWIMKULUOZVBZVBBFAWIFUMZVBZWKVBZW
      NWQWTWLWMWTCJELFWJWIMHIKNPOWJUPZWTAHUQUMZAWRWKURZQUSZWTACFUMZXCRUSZWTAJFU
      MZXCUDUSZWTAEFUMZXCTUSZWTALFUMXCUAUSZAWRWKUTZWTAMFUMXCUCUSZWTCJELFWJWIMHK
      NPXAXDXFXHXJXKXLXMWTWODJKULGWIKULUOZEJKULMWIKULUOZWTCDEUNLGMUNWJUKZWOXNXO
      VAZWTWKXPXQVBWSWKVCWTCDEJFWJHIKLGMWINPOXAXDXFWTADFUMXCSUSZXJXHXKWTAGFUMXC
      UBUSZXMXLVDVEVFZVGZWTEJMWIFHIKNPOXDXJXHXMXLWTWOXNXOXTVHVIZWTCDELFWJGMHIKN
      POXAXDXFXRXJXKXSXMWTAXPXCUEUSZVJVLWTAJCEIULUMZXCUFUSVKWTCDJLFWJGWIHKNPXAX
      DXFXRXHXKXSXLWTCDELFWJGMHIKNPOXAXDXFXRXJXKXSXMYCVMWTWOXNXOXTVNWTCJLWIFHIK
      NPOXDXFXHXKXLYAVIVLVOWTWOWPYAYBVOVOABCDELFGMHHVPUJZJNQRSTUAUBUCYEUPZUDUEA
      JCEYEULUMZCEUOZWDCEAYHVBYHYGAYHVCVQACEVRZVBZYGYHYJYGYDCJEIULUMZECJIULUMZV
      SYJYDYKYLYJAYDAYIVTZUFUSWAYJFHIYECEJNYFOYJAXBYMQUSYJAXEYMRUSYJAXIYMTUSAYI
      VCYJAXGYMUDUSWBWCWEWFWGWH $.
  $}

  ${
    inagcgratrgmain.p $e |- P = ( Base ` G ) $.
    inagcgratrgmain.i $e |- I = ( Itv ` G ) $.
    inagcgratrgmain.k $e |- K = ( hlG ` G ) $.
    inagcgratrgmain.g $e |- ( ph -> G e. TarskiG ) $.
    inagcgratrgmain.d $e |- ( ph -> D e. P ) $.
    inagcgratrgmain.e $e |- ( ph -> E e. P ) $.
    inagcgratrgmain.w $e |- ( ph -> W e. P ) $.
    inagcgratrgmain.x $e |- ( ph -> X e. P ) $.
    inagcgratrgmain.y $e |- ( ph -> Y e. P ) $.
    inagcgratrgmain.z $e |- ( ph -> Z e. P ) $.
    inagcgratrgmain.j $e |- ( ph -> J e. P ) $.
    inagcgratrgmain.s $e |- ( ph -> S e. P ) $.
    inagcgratrgmain.t $e |- ( ph -> T e. P ) $.
    inagcgratrgmain.q $e |- ( ph -> Q e. P ) $.
    inagcgratrgmain.de $e |- ( ph -> D =/= E ) $.
    inagcgratrgmain.jw $e |- ( ph -> J ( K ` E ) W ) $.
    inagcgratrgmain.sx $e |- ( ph -> S ( K ` Y ) X ) $.
    inagcgratrgmain.tz $e |- ( ph -> T ( K ` Y ) Z ) $.
    inagcgratrgmain.q1 $e |- ( ph -> Q e. ( S I T ) ) $.
    inagcgratrgmain.sub $e |- ( ph -> <" D E J "> ( cgrG ` G ) <" S Y Q "> ) $.
    ${
      inagcgratrgmain.m $e |- .- = ( dist ` G ) $.
      $( In-angle transport, the non-degenerate main case, with its three
         constructions carried as hypotheses: ` J ` the segment point from
         ~ isinag , ` S ` and ` T ` the normalized target arms from ~ iscgrag ,
         and ` Q ` the transferred point from ~ cgrgptxfr .  Concludes the body
         of ~ cgrainag 's existential at the witness ` Q ` . **No ~ acopy and
         no half-plane fact**: the witness is the transferred point, not a
         fresh angle copy, which is what removes the non-collinearity
         obligations.  (Contributed by JAG, 12-Aug-2026.) $)
      inagcgratrgmain $p |- ( ph -> ( Q ( inA ` G ) <" X Y Z "> /\ <" D E W ">
          ( cgrA ` G ) <" X Y Q "> ) ) $=
        ( cs3 cinag cfv ccgra cstrkg hlne1 ccgrg eqid cgr3simp2 necomd tgcgrneq
        wbr wceq hlid isinagd hlcomd inaghl cgrcgra cgrahl1 cgracom cgrahl2 jca
        olcd ) ADNOPURHUSUTVIBGMURNODURHVAUTVIAEOFNCPHIKDDQRSUJUHUEUITAEOFCHIKV
        BDDQRSUJUHUEUITUJAENOCHIKVBQRSUHUDUETUMVCAFPOCHIKVBQRSUIUFUETUNVCAODAGJ
        ODCHILQUQRTUBUGUEUJABGJECHVDUTODHILQUQRHVDUTVETUAUBUGUHUEUJUPVFAJGAJMGC
        HIKVBQRSUGUCUBTULVCVGVHVGUOADDOKUTVIDOVJADDOCHIKQRSUJUJUETAODAGJODCHILQ
        UQRTUBUGUEUJABGJECHVDUTODHILQUQRHVDUTVETUAUBUGUHUEUJUPVFAJGAJMGCHIKVBQR
        SUGUCUBTULVCVGVHVGVKVTVLUDUFUJAENOCHIKVBQRSUHUDUETUMVMAFPOCHIKVBQRSUIUF
        UETUNVMADDOCHIKQRSUJUJUETAODAGJODCHILQUQRTUBUGUEUJABGJECHVDUTODHILQUQRH
        VDUTVETUAUBUGUHUEUJUPVFAJGAJMGCHIKVBQRSUGUCUBTULVCVGVHVGVKVNANODBCGMHIK
        QRTSUDUEUJUAUBUCANODBCGJHIKMQRSTUDUEUJUAUBUGABGJNCODHIKQRTSUAUBUGUDUEUJ
        ABGJECODHIKNQRSTUAUBUGUHUEUJABGJECODHIKQRTSUAUBUGUHUEUJUKAJGAJMGCHIKVBQ
        RSUGUCUBTULVCVGUPVOUDAENOCHIKVBQRSUHUDUETUMVMVPVQUCAJMGCHIKVBQRSUGUCUBT
        ULVMVRVQVS $.
    $}

    ${
      $d v ph $.  $d v P $.  $d v I $.  $d v K $.  $d v G $.  $d v D $.
      $d v E $.  $d v W $.  $d v X $.  $d v Y $.  $d v Z $.  $d v J $.
      $d v S $.  $d v T $.  $d v Q $.
      $( ~ inagcgratrgmain with the existential introduced at its own witness
         ` Q ` .  Split out so that the substitution instance is built once, at
         the top level, rather than under the existential eliminations that
         produce ` S ` , ` T ` and ` Q ` .  (Contributed by JAG,
         12-Aug-2026.) $)
      inagcgratrgw $p |- ( ph -> E. v e. P ( v ( inA ` G ) <" X Y Z "> /\
          <" D E W "> ( cgrA ` G ) <" X Y v "> ) ) $=
        ( cv cs3 cinag cfv wbr ccgra wa simpr breq1d eqidd s3eqd breq2d anbi12d
        wceq cds eqid inagcgratrgmain rspcedvd ) ABUQNOPURIUSUTVACHMURNOBUQURIV
        BUTVAVCENOPURIUSUTVACHMURNOEURIVBUTVAVCBEDUJABUQEVJVCBUQNOPURIUSUTVAENO
        PURIUSUTVACHMURNOBUQURIVBUTVACHMURNOEURIVBUTVAABUQEVJVCBUQENOPURIUSUTAB
        UQEVJVDVEABUQEVJVCNOBUQURNOEURCHMURIVBUTABUQEVJVCNOBUQENOABUQEVJVCNVFAB
        UQEVJVCOVFABUQEVJVDVGVHVIACDEFGHIJKLIVKUTMNOPQRSTUAUBUCUDUEUFUGUHUIUJUK
        ULUMUNUOUPIVKUTVLVMVN $.
    $}
  $}

  ${
    $d v ph $.  $d v P $.  $d v I $.  $d v K $.  $d v G $.  $d v D $.
    $d v E $.  $d v F $.  $d v W $.  $d v X $.  $d v Y $.  $d v Z $.  $d v J $.
    $d v S $.  $d v T $.  $d y ph $.  $d y P $.  $d y I $.  $d y K $.
    $d y G $.  $d y D $.  $d y E $.  $d y F $.  $d y W $.  $d y X $.  $d y Y $.
    $d y Z $.  $d y J $.  $d y S $.  $d y T $.  $d y v $.
    inagcgratrgxfr.p $e |- P = ( Base ` G ) $.
    inagcgratrgxfr.i $e |- I = ( Itv ` G ) $.
    inagcgratrgxfr.k $e |- K = ( hlG ` G ) $.
    inagcgratrgxfr.g $e |- ( ph -> G e. TarskiG ) $.
    inagcgratrgxfr.d $e |- ( ph -> D e. P ) $.
    inagcgratrgxfr.e $e |- ( ph -> E e. P ) $.
    inagcgratrgxfr.f $e |- ( ph -> F e. P ) $.
    inagcgratrgxfr.w $e |- ( ph -> W e. P ) $.
    inagcgratrgxfr.x $e |- ( ph -> X e. P ) $.
    inagcgratrgxfr.y $e |- ( ph -> Y e. P ) $.
    inagcgratrgxfr.z $e |- ( ph -> Z e. P ) $.
    inagcgratrgxfr.j $e |- ( ph -> J e. P ) $.
    inagcgratrgxfr.s $e |- ( ph -> S e. P ) $.
    inagcgratrgxfr.t $e |- ( ph -> T e. P ) $.
    inagcgratrgxfr.de $e |- ( ph -> D =/= E ) $.
    inagcgratrgxfr.1 $e |- ( ph -> J e. ( D I F ) ) $.
    inagcgratrgxfr.jw $e |- ( ph -> J ( K ` E ) W ) $.
    inagcgratrgxfr.sx $e |- ( ph -> S ( K ` Y ) X ) $.
    inagcgratrgxfr.tz $e |- ( ph -> T ( K ` Y ) Z ) $.
    inagcgratrgxfr.2 $e |- ( ph -> <" D E F "> ( cgrG ` G ) <" S Y T "> ) $.
    $( In-angle transport with the target arms already normalized to ` S ` and
       ` T ` : ~ cgrgptxfr transfers the segment point ` J ` to a point of
       ` ( S I T ) ` , and that one existential is eliminated here.
       (Contributed by JAG, 12-Aug-2026.) $)
    inagcgratrgxfr $p |- ( ph -> E. v e. P ( v ( inA ` G ) <" X Y Z "> /\
        <" D E W "> ( cgrA ` G ) <" X Y v "> ) ) $=
      ( vy cv co wcel cs3 ccgrg cfv wbr wa wceq cinag ccgra wrex eqid cgrgptxfr
      cds cstrkg simpl syl simpr simpld wne simprd inagcgratrgw rexlimddv ) AUQ
      URZEFJUSUTZCGKVAEOWBVAIVBVCVDZVEZCKIVLVCZUSEWBWFUSVFKHWFUSWBFWFUSVFVEZVEZ
      BURZNOPVAIVGVCVDCGMVANOWIVAIVHVCVDVEBDVIUQDAUQCGHDOIJKWFEFQRWFVJTUAUBUCUI
      UFUJUHUPULVKAWBDUTZWHVEZVEZBCDWBEFGIJKLMNOPQRSWLAIVMUTAWKVNZTVOWLACDUTWMU
      AVOWLAGDUTWMUBVOWLAMDUTWMUDVOWLANDUTWMUEVOWLAODUTWMUFVOWLAPDUTWMUGVOWLAKD
      UTWMUHVOWLAEDUTWMUIVOWLAFDUTWMUJVOWLWJWHAWKVPZVQWLACGVRWMUKVOWLAKMGLVCVDW
      MUMVOWLAENOLVCZVDWMUNVOWLAFPWOVDWMUOVOWLWCWDWLWEWGWLWJWHWNVSVQZVQWLWCWDWP
      VSVTWA $.
  $}

  ${
    inagcgratrgncol.p $e |- P = ( Base ` G ) $.
    inagcgratrgncol.i $e |- I = ( Itv ` G ) $.
    inagcgratrgncol.k $e |- K = ( hlG ` G ) $.
    inagcgratrgncol.g $e |- ( ph -> G e. TarskiG ) $.
    inagcgratrgncol.d $e |- ( ph -> D e. P ) $.
    inagcgratrgncol.e $e |- ( ph -> E e. P ) $.
    inagcgratrgncol.f $e |- ( ph -> F e. P ) $.
    inagcgratrgncol.w $e |- ( ph -> W e. P ) $.
    inagcgratrgncol.x $e |- ( ph -> X e. P ) $.
    inagcgratrgncol.y $e |- ( ph -> Y e. P ) $.
    inagcgratrgncol.z $e |- ( ph -> Z e. P ) $.
    inagcgratrgncol.cgb $e
    |- ( ph -> <" D E F "> ( cgrA ` G ) <" X Y Z "> ) $.

    ${
      $d v ph $.  $d v P $.  $d v I $.  $d v K $.  $d v G $.  $d v D $.
      $d v E $.  $d v F $.  $d v W $.  $d v X $.  $d v Y $.  $d v Z $.
      $d v J $.  $d x ph $.  $d x P $.  $d x I $.  $d x K $.  $d x G $.
      $d x D $.  $d x E $.  $d x F $.  $d x W $.  $d x X $.  $d x Y $.
      $d x Z $.  $d x J $.  $d x v $.  $d y ph $.  $d y P $.  $d y I $.
      $d y K $.  $d y G $.  $d y D $.  $d y E $.  $d y F $.  $d y W $.
      $d y X $.  $d y Y $.  $d y Z $.  $d y J $.  $d y v $.  $d x y $.
      inagcgratrgncol.j $e |- ( ph -> J e. P ) $.
      inagcgratrgncol.de $e |- ( ph -> D =/= E ) $.
      inagcgratrgncol.1 $e |- ( ph -> J e. ( D I F ) ) $.
      inagcgratrgncol.jw $e |- ( ph -> J ( K ` E ) W ) $.
      $( In-angle transport once the segment point ` J ` of ~ isinag is on the
         ray ` E W ` : ~ iscgrag normalizes the target arms and its two
         existentials are eliminated here, leaving ~ inagcgratrgxfr to do the
         transfer.  (Contributed by JAG, 12-Aug-2026.) $)
      inagcgratrgncol $p |- ( ph -> E. v e. P ( v ( inA ` G ) <" X Y Z "> /\
          <" D E W "> ( cgrA ` G ) <" X Y v "> ) ) $=
        ( vx vy cs3 cv ccgrg cfv wbr w3a wrex cinag ccgra cds wceq eqid iscgrag
        wa co simpl reximi wcel cstrkg simpll simplr simpld simprd simpr simp2d
        syl wne simp3d simp1d inagcgratrgxfr ex rexlimdvva mpd ) ACEFUMUKUNMULU
        NUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURULDUSUKDUSBUNLMNUMGUTUPUQCEKUMLMBUNUM
        GVAUPUQVFBDUSACEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURMUKUNGVBUP
        VGECGVBUPVGVCMULUNGVBUPVGEFGVBUPVGVCVFVFULDUSUKDUSCEFUMUKUNMULUNUMGUOUP
        UQUKUNLMJUPUQULUNNMJUPUQURULDUSUKDUSAUKULCEFLDMNGHJGVBUPOPQGVBUPVDRSTUA
        UCUDUEUFVECEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURMUKUNGVBUPVGEC
        GVBUPVGVCMULUNGVBUPVGEFGVBUPVGVCVFVFULDUSCEFUMUKUNMULUNUMGUOUPUQUKUNLMJ
        UPUQULUNNMJUPUQURULDUSUKDCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQU
        RMUKUNGVBUPVGECGVBUPVGVCMULUNGVBUPVGEFGVBUPVGVCVFVFCEFUMUKUNMULUNUMGUOU
        PUQUKUNLMJUPUQULUNNMJUPUQURULDCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJ
        UPUQURMUKUNGVBUPVGECGVBUPVGVCMULUNGVBUPVGEFGVBUPVGVCVFVHVIVIVRACEFUMUKU
        NMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURBUNLMNUMGUTUPUQCEKUMLMBUNUMGVAUP
        UQVFBDUSUKULDDAUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUN
        NMJUPUQURBUNLMNUMGUTUPUQCEKUMLMBUNUMGVAUPUQVFBDUSAUKUNDVJULUNDVJVFVFCEF
        UMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVFBCDUKUNULUNEFGHIJKLMNOPQA
        UKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVFAGVK
        VJAUKUNDVJULUNDVJVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVLRVR
        AUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVFACD
        VJAUKUNDVJULUNDVJVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVLSVR
        AUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVFAED
        VJAUKUNDVJULUNDVJVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVLTVR
        AUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVFAFD
        VJAUKUNDVJULUNDVJVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVLUAV
        RAUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVFAK
        DVJAUKUNDVJULUNDVJVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVLUB
        VRAUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVFA
        LDVJAUKUNDVJULUNDVJVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVLU
        CVRAUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVF
        AMDVJAUKUNDVJULUNDVJVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVL
        UDVRAUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURV
        FANDVJAUKUNDVJULUNDVJVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURV
        LUEVRAUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQUR
        VFAIDVJAUKUNDVJULUNDVJVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQUR
        VLUGVRAUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQU
        RVFUKUNDVJULUNDVJAUKUNDVJULUNDVJVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULU
        NNMJUPUQURVMVNAUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUN
        NMJUPUQURVFUKUNDVJULUNDVJAUKUNDVJULUNDVJVFCEFUMUKUNMULUNUMGUOUPUQUKUNLM
        JUPUQULUNNMJUPUQURVMVOAUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJ
        UPUQULUNNMJUPUQURVFACEVSAUKUNDVJULUNDVJVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJ
        UPUQULUNNMJUPUQURVLUHVRAUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLM
        JUPUQULUNNMJUPUQURVFAICFHVGVJAUKUNDVJULUNDVJVFCEFUMUKUNMULUNUMGUOUPUQUK
        UNLMJUPUQULUNNMJUPUQURVLUIVRAUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQU
        KUNLMJUPUQULUNNMJUPUQURVFAIKEJUPUQAUKUNDVJULUNDVJVFCEFUMUKUNMULUNUMGUOU
        PUQUKUNLMJUPUQULUNNMJUPUQURVLUJVRAUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUO
        UPUQUKUNLMJUPUQULUNNMJUPUQURVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJ
        UPUQAUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURV
        PVQAUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVF
        CEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQAUKUNDVJULUNDVJVFVFCEFUMUK
        UNMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVPVTAUKUNDVJULUNDVJVFVFCEFUMUKU
        NMULUNUMGUOUPUQUKUNLMJUPUQULUNNMJUPUQURVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJ
        UPUQULUNNMJUPUQAUKUNDVJULUNDVJVFVFCEFUMUKUNMULUNUMGUOUPUQUKUNLMJUPUQULU
        NNMJUPUQURVPWAWBWCWDWE $.
    $}

    ${
      $d v ph $.  $d v P $.  $d v I $.  $d v K $.  $d v L $.  $d v G $.
      $d v D $.  $d v E $.  $d v F $.  $d v W $.  $d v X $.  $d v Y $.
      $d v Z $.  $d x ph $.  $d x P $.  $d x I $.  $d x K $.  $d x L $.
      $d x G $.  $d x D $.  $d x E $.  $d x F $.  $d x W $.  $d x X $.
      $d x Y $.  $d x Z $.  $d x v $.
      inagcgratrgn.l $e |- L = ( LineG ` G ) $.
      inagcgratrgn.in $e |- ( ph -> W ( inA ` G ) <" D E F "> ) $.
      inagcgratrgn.1 $e |- ( ph -> -. ( W e. ( D L E ) \/ D = E ) ) $.
      $( In-angle transport, non-collinear case: unfold ~ isinag , eliminate
         its segment-point existential, and dispatch on the disjunct it carries
         -- ` x = E ` to ~ inagcgrabtwn , ` x ( K `` E ) W ` to
         ~ inagcgratrgncol .  (Contributed by JAG, 12-Aug-2026.) $)
      inagcgratrgn $p |- ( ph -> E. v e. P ( v ( inA ` G ) <" X Y Z "> /\
          <" D E W "> ( cgrA ` G ) <" X Y v "> ) ) $=
        ( vx cv co wcel wceq cfv wbr wo wa cs3 cinag wrex wne w3a cstrkg isinag
        ccgra mpbid simprd simpl syl adantr simpr simpld eleq1d wn inagcgrabtwn
        inagne1 inagcgratrgncol mpjaodan rexlimddv ) AUJUKCFHULUMUJUKEUNUJUKKEI
        UOUPUQURBUKLMNUSGUTUOUPCEKUSLMBUKUSGVFUOUPURBDVAUJDACEVBFEVBKEVBVCUJUKC
        FHULUMUJUKEUNUJUKKEIUOUPUQURUJDVAAKCEFUSGUTUOUPCEVBFEVBKEVBVCUJUKCFHULU
        MUJUKEUNUJUKKEIUOUPUQURUJDVAURUHAUJCEFDGHIVDKOPQUBSTUARVEVGVHAUJUKDUMUJ
        UKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURUJUKEUNBUKLMNUSGUTUOUPCEKUSLMBUKUSGV
        FUOUPURBDVAUJUKKEIUOUPAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURUJUK
        EUNURBCDEFGHIJKLMNOPQUGAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURGVD
        UMUJUKEUNAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURAGVDUMAUJUKDUMUJU
        KCFHULUMUJUKEUNUJUKKEIUOUPUQURURVIRVJVKAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKE
        IUOUPUQURURURCDUMUJUKEUNAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURAC
        DUMAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURVISVJVKAUJUKDUMUJUKCFHULU
        MUJUKEUNUJUKKEIUOUPUQURURUREDUMUJUKEUNAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEI
        UOUPUQURURURAEDUMAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURVITVJVKAUJU
        KDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURFDUMUJUKEUNAUJUKDUMUJUKCFHULUM
        UJUKEUNUJUKKEIUOUPUQURURURAFDUMAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQU
        RURVIUAVJVKAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURKDUMUJUKEUNAUJU
        KDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURAKDUMAUJUKDUMUJUKCFHULUMUJUKEU
        NUJUKKEIUOUPUQURURVIUBVJVKAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURUR
        LDUMUJUKEUNAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURALDUMAUJUKDUMUJ
        UKCFHULUMUJUKEUNUJUKKEIUOUPUQURURVIUCVJVKAUJUKDUMUJUKCFHULUMUJUKEUNUJUK
        KEIUOUPUQURURURMDUMUJUKEUNAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURUR
        AMDUMAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURVIUDVJVKAUJUKDUMUJUKCFH
        ULUMUJUKEUNUJUKKEIUOUPUQURURURNDUMUJUKEUNAUJUKDUMUJUKCFHULUMUJUKEUNUJUK
        KEIUOUPUQURURURANDUMAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURVIUEVJVK
        AUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURCEFUSLMNUSGVFUOUPUJUKEUNAU
        JUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURACEFUSLMNUSGVFUOUPAUJUKDUMUJ
        UKCFHULUMUJUKEUNUJUKKEIUOUPUQURURVIUFVJVKAUJUKDUMUJUKCFHULUMUJUKEUNUJUK
        KEIUOUPUQURURURUJUKEUNURUJUKCFHULUMECFHULUMAUJUKDUMUJUKCFHULUMUJUKEUNUJ
        UKKEIUOUPUQURURURUJUKCFHULUMUJUKEUNAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOU
        PUQURURURUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQAUJUKDUMUJUKCFHULUMUJUKEUNUJUKK
        EIUOUPUQURURURUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURAUJUKDUMUJUKCFHUL
        UMUJUKEUNUJUKKEIUOUPUQURURVLVHVMVKAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUP
        UQURURURUJUKEUNURUJUKECFHULAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURU
        RUJUKEUNVLVNVGAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURKCEJULUMCEUN
        UQVOUJUKEUNAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURAKCEJULUMCEUNUQ
        VOAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURVIUIVJVKVPAUJUKDUMUJUKCFHU
        LUMUJUKEUNUJUKKEIUOUPUQURURURUJUKKEIUOUPURBCDEFGHUJUKIKLMNOPQAUJUKDUMUJ
        UKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURGVDUMUJUKKEIUOUPAUJUKDUMUJUKCFHULUMU
        JUKEUNUJUKKEIUOUPUQURURURAGVDUMAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQU
        RURVIRVJVKAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURCDUMUJUKKEIUOUPA
        UJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURACDUMAUJUKDUMUJUKCFHULUMUJU
        KEUNUJUKKEIUOUPUQURURVISVJVKAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURUR
        UREDUMUJUKKEIUOUPAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURAEDUMAUJU
        KDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURVITVJVKAUJUKDUMUJUKCFHULUMUJUKEU
        NUJUKKEIUOUPUQURURURFDUMUJUKKEIUOUPAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOU
        PUQURURURAFDUMAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURVIUAVJVKAUJUKD
        UMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURKDUMUJUKKEIUOUPAUJUKDUMUJUKCFHUL
        UMUJUKEUNUJUKKEIUOUPUQURURURAKDUMAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPU
        QURURVIUBVJVKAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURLDUMUJUKKEIUO
        UPAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURALDUMAUJUKDUMUJUKCFHULUM
        UJUKEUNUJUKKEIUOUPUQURURVIUCVJVKAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQ
        URURURMDUMUJUKKEIUOUPAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURAMDUM
        AUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURVIUDVJVKAUJUKDUMUJUKCFHULUMU
        JUKEUNUJUKKEIUOUPUQURURURNDUMUJUKKEIUOUPAUJUKDUMUJUKCFHULUMUJUKEUNUJUKK
        EIUOUPUQURURURANDUMAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURVIUEVJVKA
        UJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURCEFUSLMNUSGVFUOUPUJUKKEIUOU
        PAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURACEFUSLMNUSGVFUOUPAUJUKDU
        MUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURVIUFVJVKAUJUKDUMUJUKCFHULUMUJUKEUNU
        JUKKEIUOUPUQURURURUJUKDUMUJUKKEIUOUPAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUO
        UPUQURURURUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURAUJUKDUMUJUKCFHULUMUJ
        UKEUNUJUKKEIUOUPUQURURVLVMVKAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURUR
        URCEVBUJUKKEIUOUPAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURACEVBAUJU
        KDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURVIACEFDGHIKOPQUBSTUARUHVQVJVKAUJ
        UKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURUJUKCFHULUMUJUKKEIUOUPAUJUKDU
        MUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQAU
        JUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURUJUKDUMUJUKCFHULUMUJUKEUNUJU
        KKEIUOUPUQURAUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURVLVHVMVKAUJUKDUM
        UJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURURUJUKKEIUOUPVLVRAUJUKDUMUJUKCFHULUM
        UJUKEUNUJUKKEIUOUPUQURURURUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQAUJUKDUMUJUKCF
        HULUMUJUKEUNUJUKKEIUOUPUQURURURUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQUR
        AUJUKDUMUJUKCFHULUMUJUKEUNUJUKKEIUOUPUQURURVLVHVHVSVT $.
    $}
  $}


$( Angle order ( ` leA ` ) and its witnesses: passing between "inside the
   angle" and ` leA ` , transporting a witness across a congruent target angle,
   and replacing either compared angle by a congruent one. $)

  ${
    inaglea.p $e |- P = ( Base ` G ) $.
    inaglea.i $e |- I = ( Itv ` G ) $.
    inaglea.k $e |- K = ( hlG ` G ) $.
    inaglea.g $e |- ( ph -> G e. TarskiG ) $.
    inaglea.a $e |- ( ph -> A e. P ) $.
    inaglea.b $e |- ( ph -> B e. P ) $.
    inaglea.c $e |- ( ph -> C e. P ) $.
    inaglea.y $e |- ( ph -> Y e. P ) $.
    inaglea.1 $e |- ( ph -> C ( inA ` G ) <" A B Y "> ) $.
    $( If ` C ` lies inside angle ` <" A B Y "> ` , then angle ` <" A B C "> `
       is less than or equal to ` <" A B Y "> ` .  (Contributed by JAG,
       12-Aug-2026.) $)
    inaglea $p |- ( ph -> <" A B C "> ( leA ` G ) <" A B Y "> ) $=
      ( cleag cfv eqid inagne1 inagne3 necomd cgraid isleagd ) ABCDBECIFFSTZDJM
      NOPNOQUGUAPRABCDEFGHJKMLNOPABCIEFGHDJKLPNOQMRUBADCABCIEFGHDJKLPNOQMRUCUDU
      EUF $.
  $}

  ${
  $( ` v ` is bound in the conclusion, so these are *mandatory* $d conditions
     and they propagate to every caller.  Without them the statement cannot be
     proved through ~ acopy , whose own frame demands its witness be distinct
     from everything in scope; ~ hlcgrex is of the same shape and carries the
     same list.  ` .- ` and ` L ` are deliberately absent: neither occurs in
     this statement, so the proof supplies them internally with ~ eqid rather
     than making all five callers pass them. $)
    $d ph v $.  $d P v $.  $d I v $.  $d K v $.  $d G v $.  $d D v $.
    $d E v $.  $d F v $.  $d W v $.  $d X v $.  $d Y v $.  $d Z v $.
    cgrainag.p $e |- P = ( Base ` G ) $.
    cgrainag.i $e |- I = ( Itv ` G ) $.
    cgrainag.k $e |- K = ( hlG ` G ) $.
    cgrainag.g $e |- ( ph -> G e. TarskiG ) $.
    cgrainag.d $e |- ( ph -> D e. P ) $.
    cgrainag.e $e |- ( ph -> E e. P ) $.
    cgrainag.f $e |- ( ph -> F e. P ) $.
    cgrainag.x $e |- ( ph -> X e. P ) $.
    cgrainag.y $e |- ( ph -> Y e. P ) $.
    cgrainag.z $e |- ( ph -> Z e. P ) $.
    cgrainag.w $e |- ( ph -> W e. P ) $.
    cgrainag.in $e |- ( ph -> W ( inA ` G ) <" D E F "> ) $.
    cgrainag.cgb $e
    |- ( ph -> <" D E F "> ( cgrA ` G ) <" X Y Z "> ) $.
    $( Target-side in-angle transport: if ` W ` lies inside angle
       ` <" D E F "> ` and that angle is congruent to ` <" X Y Z "> ` , then
       some point inside ` <" X Y Z "> ` makes ` <" X Y v "> ` congruent to the
       sub-angle ` <" D E W "> ` .  The geometric core of ~ leawittrg .
       (Contributed by JAG, 12-Aug-2026.) $)
    cgrainag $p |- ( ph -> E. v e. P ( v ( inA ` G ) <" X Y Z "> /\ <" D E W ">
        ( cgrA ` G ) <" X Y v "> ) ) $=
      ( clng cfv co wcel wceq wo cv cs3 cinag wbr ccgra wa wrex wn cstrkg simpr
      adantr inagcgrasubhl inagcgrasubbtwn syl hlcomd orcd olcd eqid wi inagne1
      simpl neneqd orel2 mpd lnhl mpjaodan inagcgratrgn exmid a1i ) AJCEGUGUHUI
      UJCEUKULBUMKLMUNGUOUHUPCEJUNKLBUMUNGUQUHUPURBDUSJCEGUGUHUIUJCEUKULUTAJCEG
      UGUHUIUJCEUKULURCJEIUHUPBUMKLMUNGUOUHUPCEJUNKLBUMUNGUQUHUPURBDUSECJHUIUJA
      JCEGUGUHUIUJCEUKULURCJEIUHUPURBCDEFGHIJKLMNOPAJCEGUGUHUIUJCEUKULURGVAUJCJ
      EIUHUPAGVAUJJCEGUGUHUIUJCEUKULQVCVCAJCEGUGUHUIUJCEUKULURCDUJCJEIUHUPACDUJ
      JCEGUGUHUIUJCEUKULRVCVCAJCEGUGUHUIUJCEUKULUREDUJCJEIUHUPAEDUJJCEGUGUHUIUJ
      CEUKULSVCVCAJCEGUGUHUIUJCEUKULURFDUJCJEIUHUPAFDUJJCEGUGUHUIUJCEUKULTVCVCA
      JCEGUGUHUIUJCEUKULURJDUJCJEIUHUPAJDUJJCEGUGUHUIUJCEUKULUDVCVCAJCEGUGUHUIU
      JCEUKULURKDUJCJEIUHUPAKDUJJCEGUGUHUIUJCEUKULUAVCVCAJCEGUGUHUIUJCEUKULURLD
      UJCJEIUHUPALDUJJCEGUGUHUIUJCEUKULUBVCVCAJCEGUGUHUIUJCEUKULURMDUJCJEIUHUPA
      MDUJJCEGUGUHUIUJCEUKULUCVCVCAJCEGUGUHUIUJCEUKULURCEFUNKLMUNGUQUHUPCJEIUHU
      PACEFUNKLMUNGUQUHUPJCEGUGUHUIUJCEUKULUFVCVCAJCEGUGUHUIUJCEUKULURCJEIUHUPV
      BVDAJCEGUGUHUIUJCEUKULURECJHUIUJURBCDEFGHIJKLMNOPAJCEGUGUHUIUJCEUKULURGVA
      UJECJHUIUJAGVAUJJCEGUGUHUIUJCEUKULQVCVCAJCEGUGUHUIUJCEUKULURCDUJECJHUIUJA
      CDUJJCEGUGUHUIUJCEUKULRVCVCAJCEGUGUHUIUJCEUKULUREDUJECJHUIUJAEDUJJCEGUGUH
      UIUJCEUKULSVCVCAJCEGUGUHUIUJCEUKULURFDUJECJHUIUJAFDUJJCEGUGUHUIUJCEUKULTV
      CVCAJCEGUGUHUIUJCEUKULURJDUJECJHUIUJAJDUJJCEGUGUHUIUJCEUKULUDVCVCAJCEGUGU
      HUIUJCEUKULURKDUJECJHUIUJAKDUJJCEGUGUHUIUJCEUKULUAVCVCAJCEGUGUHUIUJCEUKUL
      URLDUJECJHUIUJALDUJJCEGUGUHUIUJCEUKULUBVCVCAJCEGUGUHUIUJCEUKULURMDUJECJHU
      IUJAMDUJJCEGUGUHUIUJCEUKULUCVCVCAJCEGUGUHUIUJCEUKULURJCEFUNGUOUHUPECJHUIU
      JAJCEFUNGUOUHUPJCEGUGUHUIUJCEUKULUEVCVCAJCEGUGUHUIUJCEUKULURCEFUNKLMUNGUQ
      UHUPECJHUIUJACEFUNKLMUNGUQUHUPJCEGUGUHUIUJCEUKULUFVCVCAJCEGUGUHUIUJCEUKUL
      URECJHUIUJVBVEAJCEGUGUHUIUJCEUKULURJCEIUHUPCJEIUHUPECJHUIUJULECJHUIUJAJCE
      GUGUHUIUJCEUKULURJCEIUHUPURCJEIUHUPECJHUIUJAJCEGUGUHUIUJCEUKULURJCEIUHUPU
      RJCEDGHIVANOPAJCEGUGUHUIUJCEUKULURJCEIUHUPURAJCEGUGUHUIUJCEUKULURJDUJAJCE
      GUGUHUIUJCEUKULURJCEIUHUPVMAJDUJJCEGUGUHUIUJCEUKULUDVCVFAJCEGUGUHUIUJCEUK
      ULURJCEIUHUPURAJCEGUGUHUIUJCEUKULURCDUJAJCEGUGUHUIUJCEUKULURJCEIUHUPVMACD
      UJJCEGUGUHUIUJCEUKULRVCVFAJCEGUGUHUIUJCEUKULURJCEIUHUPURAJCEGUGUHUIUJCEUK
      ULUREDUJAJCEGUGUHUIUJCEUKULURJCEIUHUPVMAEDUJJCEGUGUHUIUJCEUKULSVCVFAJCEGU
      GUHUIUJCEUKULURJCEIUHUPURAJCEGUGUHUIUJCEUKULURGVAUJAJCEGUGUHUIUJCEUKULURJ
      CEIUHUPVMAGVAUJJCEGUGUHUIUJCEUKULQVCVFAJCEGUGUHUIUJCEUKULURJCEIUHUPVBVGVH
      AJCEGUGUHUIUJCEUKULURECJHUIUJURECJHUIUJCJEIUHUPAJCEGUGUHUIUJCEUKULURECJHU
      IUJVBVIAJCEGUGUHUIUJCEUKULURCEJCDGHIGUGUHNOPACDUJJCEGUGUHUIUJCEUKULRVCAED
      UJJCEGUGUHUIUJCEUKULSVCAJDUJJCEGUGUHUIUJCEUKULUDVCAGVAUJJCEGUGUHUIUJCEUKU
      LQVCACDUJJCEGUGUHUIUJCEUKULRVCGUGUHVJAJCEGUGUHUIUJCEUKULURJCEGUGUHUIUJCEU
      KULJCEGUGUHUIUJAJCEGUGUHUIUJCEUKULVBAJCEGUGUHUIUJCEUKULURCEUKUTJCEGUGUHUI
      UJCEUKULJCEGUGUHUIUJVKACEUKUTJCEGUGUHUIUJCEUKULACEACEFDGHIJNOPUDRSTQUEVLV
      NVCCEUKJCEGUGUHUIUJVOVFVPVQVRVRAJCEGUGUHUIUJCEUKULUTURBCDEFGHIGUGUHJKLMNO
      PAGVAUJJCEGUGUHUIUJCEUKULUTQVCACDUJJCEGUGUHUIUJCEUKULUTRVCAEDUJJCEGUGUHUI
      UJCEUKULUTSVCAFDUJJCEGUGUHUIUJCEUKULUTTVCAJDUJJCEGUGUHUIUJCEUKULUTUDVCAKD
      UJJCEGUGUHUIUJCEUKULUTUAVCALDUJJCEGUGUHUIUJCEUKULUTUBVCAMDUJJCEGUGUHUIUJC
      EUKULUTUCVCACEFUNKLMUNGUQUHUPJCEGUGUHUIUJCEUKULUTUFVCGUGUHVJAJCEFUNGUOUHU
      PJCEGUGUHUIUJCEUKULUTUEVCAJCEGUGUHUIUJCEUKULUTVBVSJCEGUGUHUIUJCEUKULJCEGU
      GUHUIUJCEUKULUTULAJCEGUGUHUIUJCEUKULVTWAVR $.
  $}

  ${
  $( Mirrors ~ cgrainag 's mandatory $d list: ` v ` is bound in the conclusion
     here too, and this proof instantiates ~ cgrainag 's witness with it. $)
    $d ph v $.  $d P v $.  $d I v $.  $d K v $.  $d G v $.  $d D v $.
    $d E v $.  $d F v $.  $d W v $.  $d X v $.  $d Y v $.  $d Z v $.  $d H v $.
    $d U v $.  $d J v $.
    leawittrg.p $e |- P = ( Base ` G ) $.
    leawittrg.i $e |- I = ( Itv ` G ) $.
    leawittrg.k $e |- K = ( hlG ` G ) $.
    leawittrg.g $e |- ( ph -> G e. TarskiG ) $.
    leawittrg.d $e |- ( ph -> D e. P ) $.
    leawittrg.e $e |- ( ph -> E e. P ) $.
    leawittrg.f $e |- ( ph -> F e. P ) $.
    leawittrg.x $e |- ( ph -> X e. P ) $.
    leawittrg.y $e |- ( ph -> Y e. P ) $.
    leawittrg.z $e |- ( ph -> Z e. P ) $.
    leawittrg.h $e |- ( ph -> H e. P ) $.
    leawittrg.u $e |- ( ph -> U e. P ) $.
    leawittrg.j $e |- ( ph -> J e. P ) $.
    leawittrg.w $e |- ( ph -> W e. P ) $.
    leawittrg.in $e |- ( ph -> W ( inA ` G ) <" D E F "> ) $.
    leawittrg.cga $e
    |- ( ph -> <" H U J "> ( cgrA ` G ) <" D E W "> ) $.
    leawittrg.cgb $e
    |- ( ph -> <" D E F "> ( cgrA ` G ) <" X Y Z "> ) $.
    $( Target-side ` leA ` witness transport: move a witness inside
       ` <" D E F "> ` across a congruent target angle ` <" X Y Z "> ` ,
       carrying the angle ` <" H U J "> ` copied at that witness with it.
       (Contributed by JAG, 12-Aug-2026.) $)
    leawittrg $p |- ( ph -> E. v e. P ( v ( inA ` G ) <" X Y Z "> /\
        <" H U J "> ( cgrA ` G ) <" X Y v "> ) ) $=
      ( cv cs3 cinag cfv wbr ccgra wcel simpr simpld cstrkg adantr simpl simprd
      wa cgratr jca cgrainag reximddv3 ) ABUNZNOPUOHUPUQURZCFMUOZNOVLUOZHUSUQZU
      RZVGZVMIEKUOZVOVPURZVGBDAVLDUTZVGZVRVGZVMVTWCVMVQWBVRVAZVBWCIEKCDOFMHNJVL
      LQRWBHVCUTZVRAWEWATVDVDSWBIDUTZVRAWFWAUGVDVDWBEDUTZVRAWGWAUHVDVDWBKDUTZVR
      AWHWAUIVDVDWBCDUTZVRAWIWAUAVDVDWBFDUTZVRAWJWAUBVDVDWBMDUTZVRAWKWAUJVDVDWB
      VSVNVPURZVRAWLWAULVDVDWBNDUTZVRAWMWAUDVDVDWBODUTZVRAWNWAUEVDVDWCAWAWBVRVE
      VFWCVMVQWDVFVHVIABCDFGHJLMNOPQRSTUAUBUCUDUEUFUJUKUMVJVK $.
  $}

  ${
    $d ph w $.  $d A w $.  $d B w $.  $d C w $.  $d D w $.  $d E w $.
    $d F w $.  $d G w $.  $d P w $.  $d X w $.  $d Y w $.  $d Z w $.
    $d ph v $.  $d A v $.  $d B v $.  $d C v $.  $d D v $.  $d E v $.
    $d F v $.  $d G v $.  $d P v $.  $d X v $.  $d Y v $.  $d Z v $.  $d v w $.
  $( ` I ` and ` K ` joined the list when ~ leawittrg 's witness became a
     mandatory variable with $d against them; both are dummies here. $)
    $d I v $.  $d K v $.  $d I w $.  $d K w $.
    leacgra2.p $e |- P = ( Base ` G ) $.
    leacgra2.i $e |- I = ( Itv ` G ) $.
    leacgra2.k $e |- K = ( hlG ` G ) $.
    leacgra2.g $e |- ( ph -> G e. TarskiG ) $.
    leacgra2.a $e |- ( ph -> A e. P ) $.
    leacgra2.b $e |- ( ph -> B e. P ) $.
    leacgra2.c $e |- ( ph -> C e. P ) $.
    leacgra2.x $e |- ( ph -> X e. P ) $.
    leacgra2.y $e |- ( ph -> Y e. P ) $.
    leacgra2.z $e |- ( ph -> Z e. P ) $.
    leacgra2.d $e |- ( ph -> D e. P ) $.
    leacgra2.e $e |- ( ph -> E e. P ) $.
    leacgra2.f $e |- ( ph -> F e. P ) $.
    leacgra2.1 $e |- ( ph -> <" A B C "> ( leA ` G ) <" X Y Z "> ) $.
    leacgra2.2 $e |- ( ph -> <" X Y Z "> ( cgrA ` G ) <" D E F "> ) $.
    $( Target-side ` leA ` transport: replacing the larger angle by a congruent
       angle preserves the angle order.  Proved from ~ leawittrg and ~ isleag ,
       the witness form of ` leA ` .  (Contributed by JAG, 12-Aug-2026.) $)
    leacgra2 $p |- ( ph -> <" A B C "> ( leA ` G ) <" D E F "> ) $=
      ( vv vw cs3 cleag cfv wbr cv cinag ccgra wa wrex wcel cstrkg adantr simpl
      simprd simpr simpld leawittrg isleag mpbid r19.29a mpbird ) ABCDULZEGHULZ
      IUMUNZUOUJUPZVNIUQUNZUOVMEGVPULIURUNZUOUSUJFUTZAUKUPZLMNULZVQUOZVMLMVTULV
      RUOZUSZVSUKFAVTFVAZUSZWDUSZUJLFCMNIBJDKVTEGHOPQWFIVBVAZWDAWHWERVCVCWFLFVA
      ZWDAWIWEUBVCVCWFMFVAZWDAWJWEUCVCVCWFNFVAZWDAWKWEUDVCVCWFEFVAZWDAWLWEUEVCV
      CWFGFVAZWDAWMWEUFVCVCWFHFVAZWDAWNWEUGVCVCWFBFVAZWDAWOWESVCVCWFCFVAZWDAWPW
      ETVCVCWFDFVAZWDAWQWEUAVCVCWGAWEWFWDVDVEWGWBWCWFWDVFZVGWGWBWCWRVEWFWAVNVRU
      OZWDAWSWEUIVCVCVHAVMWAVOUOWDUKFUTUHAUKBCDLFMNIORSTUAUBUCUDVIVJVKAUJBCDEFG
      HIORSTUAUEUFUGVIVL $.
  $}

  ${
    $d ph w $.  $d A w $.  $d B w $.  $d C w $.  $d D w $.  $d E w $.
    $d F w $.  $d G w $.  $d H w $.  $d J w $.  $d P w $.  $d U w $.
    leacgra1.p $e |- P = ( Base ` G ) $.
    leacgra1.i $e |- I = ( Itv ` G ) $.
    leacgra1.k $e |- K = ( hlG ` G ) $.
    leacgra1.g $e |- ( ph -> G e. TarskiG ) $.
    leacgra1.a $e |- ( ph -> A e. P ) $.
    leacgra1.b $e |- ( ph -> B e. P ) $.
    leacgra1.c $e |- ( ph -> C e. P ) $.
    leacgra1.d $e |- ( ph -> D e. P ) $.
    leacgra1.e $e |- ( ph -> E e. P ) $.
    leacgra1.f $e |- ( ph -> F e. P ) $.
    leacgra1.h $e |- ( ph -> H e. P ) $.
    leacgra1.u $e |- ( ph -> U e. P ) $.
    leacgra1.j $e |- ( ph -> J e. P ) $.
    leacgra1.1 $e |- ( ph -> <" A B C "> ( leA ` G ) <" D E F "> ) $.
    leacgra1.2 $e |- ( ph -> <" A B C "> ( cgrA ` G ) <" H U J "> ) $.
    $( Source-side ` leA ` transport: replacing the smaller angle by a
       congruent angle preserves the angle order.  The counterpart of
       ~ leacgra2 , proved directly from the witness form of ` leA `
       ( ~ isleag , ~ isleagd ).  (Contributed by JAG, 12-Aug-2026.) $)
    leacgra1 $p |- ( ph -> <" H U J "> ( leA ` G ) <" D E F "> ) $=
      ( vw cv cs3 cinag cfv ccgra wa cleag wcel cstrkg adantr eqid simpl simprd
      wbr simpr simpld cgracom cgratr isleagd wrex isleag mpbid r19.29a ) AUJUK
      ZEHIULZJUMUNVDZBCDULZEHVNULJUOUNZVDZUPZKGMULZVOJUQUNZVDUJFAVNFURZUPZVTUPZ
      KGMEFHIJWBVNOWDJUSURZVTAWFWCRUTUTZWDKFURZVTAWHWCUEUTUTZWDGFURZVTAWJWCUFUT
      UTZWDMFURZVTAWLWCUGUTUTZWDEFURZVTAWNWCUBUTUTZWDHFURZVTAWPWCUCUTUTZWDIFURZ
      VTAWRWCUDUTUTWBVAWEAWCWDVTVBVCZWEVPVSWDVTVEZVFWEKGMBFHCDJELVNNOPWGQWIWKWM
      WDBFURZVTAXAWCSUTUTZWDCFURZVTAXCWCTUTUTZWDDFURZVTAXEWCUAUTUTZWEBCDKFGMJLN
      OPWGQXBXDXFWIWKWMWDVQWAVRVDZVTAXGWCUIUTUTVGWOWQWSWEVPVSWTVCVHVIAVQVOWBVDV
      TUJFVJUHAUJBCDEFHIJORSTUAUBUCUDVKVLVM $.
  $}


$( Angle order under congruence of both compared angles ( ~ leacgra ), used by
   ~ tgextalt2 . $)

  ${
    leacgra.p $e |- P = ( Base ` G ) $.
    leacgra.i $e |- I = ( Itv ` G ) $.
    leacgra.k $e |- K = ( hlG ` G ) $.
    leacgra.s $e |- .<_ = ( leA ` G ) $.
    leacgra.g $e |- ( ph -> G e. TarskiG ) $.
    leacgra.a $e |- ( ph -> A e. P ) $.
    leacgra.b $e |- ( ph -> B e. P ) $.
    leacgra.c $e |- ( ph -> C e. P ) $.
    leacgra.d $e |- ( ph -> D e. P ) $.
    leacgra.e $e |- ( ph -> E e. P ) $.
    leacgra.f $e |- ( ph -> F e. P ) $.
    leacgra.h $e |- ( ph -> H e. P ) $.
    leacgra.u $e |- ( ph -> U e. P ) $.
    leacgra.j $e |- ( ph -> J e. P ) $.
    leacgra.x $e |- ( ph -> X e. P ) $.
    leacgra.y $e |- ( ph -> Y e. P ) $.
    leacgra.z $e |- ( ph -> Z e. P ) $.
    leacgra.1 $e |- ( ph -> <" A B C "> .<_ <" D E F "> ) $.
    leacgra.2 $e |- ( ph -> <" A B C "> ( cgrA ` G ) <" H U J "> ) $.
    leacgra.3 $e |- ( ph -> <" D E F "> ( cgrA ` G ) <" X Y Z "> ) $.
    $( GeoCoq l11__30 analogue: ` leA ` is preserved when both compared angles
       are replaced by congruent angles.  (Contributed by JAG, 12-Aug-2026.) $)
    leacgra $p |- ( ph -> <" H U J "> .<_ <" X Y Z "> ) $=
      ( cs3 cleag cfv wbr breqi sylib leacgra1 leacgra2 sylibr ) AKGMUSZPQRUSZJ
      UTVAZVBVHVIOVBAKGMPFQRJLNEHISTUAUCUJUKULUGUHUIUMUNUOABCDEFGHIJKLMNSTUAUCU
      DUEUFUGUHUIUJUKULABCDUSZEHIUSZOVBVKVLVJVBUPVKVLOVJUBVCVDUQVEURVFVHVIOVJUB
      VCVG $.
  $}


$( The exterior-angle theorem ~ tgexta and its route.  Throughout, the
   triangle is ` A B C ` with the side ` B C ` extended beyond ` C ` to ` D ` ,
   so the exterior angle is ` <" A C D "> ` and the remote interior angles are
   those at ` A ` and ` B ` .

   The construction is the classical one: reflect ` B ` through the midpoint of
   ` A ` and ` C ` .  The reflected point carries the interior angle at ` A `
   onto an angle at ` C ` ( ~ tgmircgra ) and lies inside the exterior angle
   ( ~ tgextalem1inag ), which gives the non-strict bound ~ tgextale ; the
   strictness comes from the open half-plane facts ending in ~ tgextancgra . $)

  ${
    tgmircgrg.p $e |- P = ( Base ` G ) $.
    tgmircgrg.m $e |- .- = ( dist ` G ) $.
    tgmircgrg.i $e |- I = ( Itv ` G ) $.
    tgmircgrg.l $e |- L = ( LineG ` G ) $.
    tgmircgrg.g $e |- ( ph -> G e. TarskiG ) $.
    tgmircgrg.a $e |- ( ph -> A e. P ) $.
    tgmircgrg.b $e |- ( ph -> B e. P ) $.
    tgmircgrg.c $e |- ( ph -> C e. P ) $.
    tgmircgrg.ncol $e |- ( ph -> -. ( A e. ( B L C ) \/ B = C ) ) $.
    ${
      $( Reflecting ` B ` through the midpoint of ` A ` and ` C ` carries
         triangle ` C A B ` onto ` A C P ` , where ` P ` is the reflected
         point.  The dimension condition the mid* family carries is discharged
         from the non-collinearity through ~ ncoltgdim2 , not taken as a
         hypothesis.  (Contributed by JAG, 12-Aug-2026.) $)
      tgmircgrg $p |- ( ph -> <" C A B "> ( cgrG ` G )
          <" A C ( ( ( pInvG ` G ) ` ( A ( midG ` G ) C ) ) ` B ) "> ) $=
        ( cfv co ccgrg cmid cmir ncoltgdim2 midcl mircl tgcgrcoml ismidb mpbird
        eqid eqidd wceq oveq1d miriso eqcomd fveq2d mirmir oveq2d eqtr3d trgcgr
        eqtrd ) ADBCBEFUASDCBDFUBSTFUCSSSFIJKFUASUJNQOPOQABDFUBSTEFUCSFGHBDFUBS
        TFUCSSICJKLMFUCSUJNABDEFGIJKLNAEFGHCDBJMLNPQORUDOQUEBDFUBSTFUCSSUJPUFAB
        DBDEFGIJKLNOQOQABDITUKUGADCBDFUBSTFUCSSSITBCITADCBDFUBSTFUCSSSITBBDFUBS
        TFUCSSSCBDFUBSTFUCSSSITBCITADBBDFUBSTFUCSSSCBDFUBSTFUCSSSIADBBDFUBSTFUC
        SSSULBDFUBSTBDFUBSTULABDFUBSTUKABDEFUCSFGBDFUBSTIJKLNAEFGHCDBJMLNPQORUD
        OQFUCSUJABDEFGIJKLNAEFGHCDBJMLNPQORUDOQUEUHUIUMABDFUBSTEFUCSFGHBDFUBSTF
        UCSSIBCJKLMFUCSUJNABDEFGIJKLNAEFGHCDBJMLNPQORUDOQUEBDFUBSTFUCSSUJOPUNVA
        UOACBDFUBSTFUCSSSDBDFUBSTFUCSSSITCDITCBDFUBSTFUCSSSBITABDFUBSTEFUCSFGHB
        DFUBSTFUCSSICDJKLMFUCSUJNABDEFGIJKLNAEFGHCDBJMLNPQORUDOQUEBDFUBSTFUCSSU
        JPQUNADBDFUBSTFUCSSSBCBDFUBSTFUCSSSIADBDFUBSTFUCSSSBBDFUBSTFUCSSSBDFUBS
        TFUCSSSBADBBDFUBSTFUCSSSBDFUBSTFUCSSADBBDFUBSTFUCSSSULBDFUBSTBDFUBSTULA
        BDFUBSTUKABDEFUCSFGBDFUBSTIJKLNAEFGHCDBJMLNPQORUDOQFUCSUJABDEFGIJKLNAEF
        GHCDBJMLNPQORUDOQUEUHUIUPABDFUBSTBEFUCSFGHBDFUBSTFUCSSIJKLMFUCSUJNABDEF
        GIJKLNAEFGHCDBJMLNPQORUDOQUEBDFUBSTFUCSSUJOUQVAURUSUT $.
    $}

    ${
      $( The angle congruence the exterior-angle theorem opens with: the
         interior angle at ` A ` in triangle ` C A B ` is congruent to the
         angle at ` C ` in the midpoint-reflected triangle.  This is ~ cgrcgra
         over ~ tgmircgrg ; the vertex distinctnesses come from the
         non-collinearity via ~ tgbcne and ~ tgacne .  (Contributed by JAG,
         12-Aug-2026.) $)
      tgmircgra $p |- ( ph -> <" C A B "> ( cgrA ` G )
          <" A C ( ( ( pInvG ` G ) ` ( A ( midG ` G ) C ) ) ` B ) "> ) $=
        ( cfv cmir cmid co chlg ncoltgdim2 midcl tgbcne tgacne necomd tgmircgrg
        eqid mircl cgrcgra ) ADBCBEDCBDFUASUBFTSSSFGFUCSJLNFUCSUJQOPOQABDFUASUB
        EFTSFGHBDFUASUBFTSSICJKLMFTSUJNABDEFGIJKLNAEFGHCDBJMLNPQORUDOQUEBDFUASU
        BFTSSUJPUKACDBEFGHJLMNPQORUFACBACDBEFGHJLMNPQORUGUHABCDEFGHIJKLMNOPQRUI
        UL $.
    $}

    ${
      $( The midpoint-reflected point is off line ` A C ` .  If it were on that
         line, ~ mirln -- whose centre-on-the-line hypothesis is the midpoint,
         itself on ` A C ` -- would put its reflection there too, and ~ mirmir
         says that reflection is ` B ` , contradicting the triangle's
         non-collinearity.  This is the strengthening ` inA ` cannot give: it
         is what turns "inside the angle" into an open half-plane fact.
         (Contributed by JAG, 12-Aug-2026.) $)
      tgextamirn $p |- ( ph -> -. ( ( ( pInvG ` G ) ` ( A ( midG ` G ) C ) ) `
          B ) e. ( A L C ) ) $=
        ( cfv co cmid cmir wcel wn wceq wo wa ncolrot1 ncolcom ioran sylib eqid
        simpld cstrkg adantr ncoltgdim2 midcl mirmir ncolne2 tgelrnln btwncolg1
        crn midbtwn neneqd olcnd simpr mirln eqeltrrd mtand ) ACBDFUASTFUBSSSBD
        HTUCCBDHTUCACBDHTUCUDBDUEUDACBDHTUCBDUEUFUDCBDHTUCUDBDUEUDUGAEFGHDBCJML
        NQOPAEFGHCDBJMLNPQORUHUICBDHTUCBDUEUJUKUMACBDFUASTFUBSSSBDHTUCUGCBDFUAS
        TFUBSSSBDFUASTFUBSSSCBDHTACBDFUASTFUBSSSBDHTUCUGBDFUASTCEFUBSFGHBDFUAST
        FUBSSIJKLMFUBSULAFUNUCCBDFUASTFUBSSSBDHTUCNUOABDFUASTEUCCBDFUASTFUBSSSB
        DHTUCABDEFGIJKLNAEFGHCDBJMLNPQORUPOQUQUOBDFUASTFUBSSULACEUCCBDFUASTFUBS
        SSBDHTUCPUOURACBDFUASTFUBSSSBDHTUCUGBDFUASTCBDFUASTFUBSSSBDHTEFUBSFGHBD
        FUASTFUBSSIJKLMFUBSULAFUNUCCBDFUASTFUBSSSBDHTUCNUOBDFUASTFUBSSULABDHTHV
        BUCCBDFUASTFUBSSSBDHTUCAEFGHBDJLMNOQAEFGHBCDJLMNOPQRUSUTUOABDFUASTBDHTU
        CCBDFUASTFUBSSSBDHTUCABDFUASTBDHTUCBDUEAEFGHBDBDFUASTJMLNOQABDEFGIJKLNA
        EFGHCDBJMLNPQORUPOQUQABDEFGIJKLNAEFGHCDBJMLNPQORUPOQVCVAABDAEFGHBCDJLMN
        OPQRUSVDVEUOACBDFUASTFUBSSSBDHTUCVFVGVHVI $.
    $}
  $}

  ${
    tgextancd.p $e |- P = ( Base ` G ) $.
    tgextancd.m $e |- .- = ( dist ` G ) $.
    tgextancd.i $e |- I = ( Itv ` G ) $.
    tgextancd.l $e |- L = ( LineG ` G ) $.
    tgextancd.g $e |- ( ph -> G e. TarskiG ) $.
    tgextancd.a $e |- ( ph -> A e. P ) $.
    tgextancd.b $e |- ( ph -> B e. P ) $.
    tgextancd.c $e |- ( ph -> C e. P ) $.
    tgextancd.d $e |- ( ph -> D e. P ) $.
    tgextancd.ext $e |- ( ph -> C e. ( B I D ) ) $.
    tgextancd.ncol $e |- ( ph -> -. ( A e. ( B L C ) \/ B = C ) ) $.
    tgextancd.ne $e |- ( ph -> C =/= D ) $.
    $( The target-side non-collinearity of the exterior angle.  Line ` C D ` is
       line ` C B ` -- ` C ` lies between ` B ` and ` D ` , and ` C =/= D ` --
       so ` A ` is off it exactly because the triangle is non-degenerate.  This
       is ~ acopyeu 's acopy.2 frame hypothesis in ~ tgextancgra , and it is
       what excludes ~ isinag 's ` x = C ` branch in ~ tgextahp .  (Contributed
       by JAG, 12-Aug-2026.) $)
    tgextancd $p |- ( ph -> -. ( A e. ( C L D ) \/ C = D ) ) $=
      ( co wcel wn wceq wa wo ioran sylib simpld simprd neqned necomd tgbtwncom
      ncolcom btwncolg2 olcnd tglineelsb2 eleq2d mtbid neneqd jca sylibr ) ABDE
      IUCZUDZUEZDEUFZUEZUGVFVHUHUEAVGVIABDCIUCZUDZVFAVKUEZDCUFZUEZAVKVMUHUEVLVN
      UGAFGHICDBKNMOQRPUAUPVKVMUIUJZUKAVJVEBAFDCEGHIKMNORQADCAVLVNVOULZUMSADEUB
      UNAEVJUDVMAFGHIDCEKNMORQSACDEFGHJKLMOQRSTUOUQVPURUSUTVAADEUBVBVCVFVHUIVD
      $.
  $}

  ${
    $d a b $.  $d a t $.  $d b t $.  $d u v $.  $d u w $.  $d v w $.  $d u a $.
    $d u b $.  $d u t $.  $d v a $.  $d v b $.  $d v t $.  $d w a $.  $d w b $.
    $d w t $.  $d ph u $.  $d ph v $.  $d ph w $.  $d P u $.  $d P v $.
    $d P w $.  $d I u $.  $d I v $.  $d I w $.  $d L u $.  $d L v $.  $d L w $.
    $d K u $.  $d K v $.  $d K w $.  $d G u $.  $d G v $.  $d G w $.  $d A u $.
    $d A v $.  $d A w $.  $d C u $.  $d C v $.  $d C w $.  $d D u $.  $d D v $.
    $d D w $.  $d W u $.  $d W v $.  $d W w $.  $d X u $.  $d X v $.  $d X w $.
    $d ph a $.  $d ph b $.  $d ph t $.  $d P a $.  $d P b $.  $d P t $.
    $d I a $.  $d I b $.  $d I t $.  $d L a $.  $d L b $.  $d L t $.  $d K a $.
    $d K b $.  $d K t $.  $d G a $.  $d G b $.  $d G t $.  $d A a $.  $d A b $.
    $d A t $.  $d C a $.  $d C b $.  $d C t $.  $d D a $.  $d D b $.  $d D t $.
    $d W a $.  $d W b $.  $d W t $.  $d X a $.  $d X b $.  $d X t $.
    tgextahpl.p $e |- P = ( Base ` G ) $.
    tgextahpl.m $e |- .- = ( dist ` G ) $.
    tgextahpl.i $e |- I = ( Itv ` G ) $.
    tgextahpl.l $e |- L = ( LineG ` G ) $.
    tgextahpl.k $e |- K = ( hlG ` G ) $.
    tgextahpl.g $e |- ( ph -> G e. TarskiG ) $.
    tgextahpl.a $e |- ( ph -> A e. P ) $.
    tgextahpl.c $e |- ( ph -> C e. P ) $.
    tgextahpl.d $e |- ( ph -> D e. P ) $.
    tgextahpl.w $e |- ( ph -> W e. P ) $.
    tgextahpl.x $e |- ( ph -> X e. P ) $.
    tgextahpl.ncd $e |- ( ph -> -. ( A e. ( C L D ) \/ C = D ) ) $.
    tgextahpl.nw $e |- ( ph -> -. W e. ( A L C ) ) $.
    tgextahpl.xad $e |- ( ph -> X e. ( A I D ) ) $.
    tgextahpl.xk $e |- ( ph -> X ( K ` C ) W ) $.
    $( The generic open half-plane core.  From a point ` X ` between ` A ` and
       ` D ` that is on the half-line from ` C ` through ` W ` , with ` W ` off
       line ` A C ` , both ` X ` and ` D ` and both ` X ` and ` W ` land on the
       same side of line ` A C ` (two ~ colhp applications), and ~ hpgcom /
       ~ hpgtr compose them. ` X =/= C ` is read off .xk by ~ hlne1 , so no
       ` x = C ` case reaches here.  The $d s are on proof dummies only --
       ~ colhp 's class abstraction needs its own bound variables -- so nothing
       propagates to callers.  (Contributed by JAG, 12-Aug-2026.) $)
    tgextahpl $p |- ( ph -> W ( ( hpG ` G ) ` ( A L C ) ) D ) $=
      ( vt vu vv vw va vb co cv cdif wcel wa wrex copab ncolne1 tgelrnln eleq1d
      wceq simpl simpr anbi12d simpll simplr oveq12d eleq12d cbvrexdva cbvopabv
      chpg cfv wbr adantr cstrkg hlcomd hlln wne tglinecom necomd hlne1 eleqtrd
      wn tglineelsb2 eqtrd eleqtrrd mtand jca btwncolg2 tgbtwncom btwncolg3 w3a
      tglinerflx2 ishlg mpbid simp3d mpjaodan mpbird hpgcom ncolne2 tglinerflx1
      wo colhp nelne2 syl2anc btwnhl1 hpgtr ) AUHKLDBCIUNZEFGIUIUOZEXKUPZUQZUJU
      OZXMUQZURZUKUOZXLXOGUNZUQZUKXKUSZURZUIUJUTZULUMMOPRAEFGIBCMOPRSTAEFGIBCDM
      OPRSTUAUDVAZVBZUBYBULUOZXMUQZUMUOZXMUQZURZUHUOZYFYHGUNZUQZUHXKUSZURUIUJUL
      UMXLYFVDZXOYHVDZURZXQYJYAYNYQXNYGXPYIYQXLYFXMYOYPVEVCYQXOYHXMYOYPVFVCVGYQ
      XTYMUKUHXKYQXRYKVDZURZXRYKXSYLYQYRVFYSXLYFXOYHGYOYPYRVHYOYPYRVIVJVKVLVGVM
      ZUCAUHLKXKEFGIYCULUMMOPRYEUCYTUBALKXKFVNVOVOZVPLKCHVOVPZLXKUQZWFZURAUUBUU
      DUGAUUCKXKUQUEAUUCURZKLCIUNZXKUUEKLCEFGHIMOQAKEUQZUUCUBVQZALEUQZUUCUCVQZA
      CEUQZUUCTVQZAFVRUQZUUCRVQZPUUELKCEFGHVRMOQUUJUUHUULUUNAUUBUUCUGVQVSVTUUEX
      KCBIUNZUUFUUEEBCFGIMOPUUNABEUQUUCSVQZUULABCWAUUCYDVQWBZUUEUUOCLIUNUUFUUEE
      CBLFGIMOPUUNUULUUPACBWAUUCABCYDWCVQUUJALCWAZUUCALKCEFGHVRMOQUCUBTRUGWDZVQ
      UUELXKUUOAUUCVFUUQWEWGUUEECLFGIMOPUUNUULUUJACLWAUUCALCUUSWCVQWBWHWHWIWJZW
      KAUHLKCXKEFGHIYCULUMMOPRYEUCYTUBAEBCFGIMOPRSTYDWPALCKGUNUQZCLKIUNUQLKVDXE
      KCLGUNUQZAUVAUREFGILKCMPOAUUMUVARVQAUUIUVAUCVQAUUGUVAUBVQAUUKUVATVQAUVAVF
      WLAUVBURZEFGILKCMPOAUUMUVBRVQZAUUIUVBUCVQZAUUGUVBUBVQZAUUKUVBTVQZUVCCKLEF
      GJMNOUVDUVGUVFUVEAUVBVFWMWNAUURKCWAZUVAUVBXEZAUUBUURUVHUVIWOUGALKCEFGHVRM
      OQUCUBTRWQWRWSWTQXFXAXBUAALDUUAVPLDBHVOVPZUUDURAUVJUUDABDLCEFGHMOQSUAUCRT
      UFAEFGIBCDMOPRSTUAUDXCABLABXKUQUUDBLWAAEBCFGIMOPRSTYDXDZUUTBLXKXGXHWCXIUU
      TWKAUHLDBXKEFGHIYCULUMMOPRYEUCYTUAUVKAEFGILDBMPORUCUASUFWLQXFXAXJ $.
  $}

  ${
    tgextalem1inag.p $e |- P = ( Base ` G ) $.
    tgextalem1inag.m $e |- .- = ( dist ` G ) $.
    tgextalem1inag.i $e |- I = ( Itv ` G ) $.
    tgextalem1inag.l $e |- L = ( LineG ` G ) $.
    tgextalem1inag.k $e |- K = ( hlG ` G ) $.
    tgextalem1inag.g $e |- ( ph -> G e. TarskiG ) $.
    tgextalem1inag.a $e |- ( ph -> A e. P ) $.
    tgextalem1inag.b $e |- ( ph -> B e. P ) $.
    tgextalem1inag.c $e |- ( ph -> C e. P ) $.
    tgextalem1inag.d $e |- ( ph -> D e. P ) $.
    tgextalem1inag.ext $e |- ( ph -> C e. ( B I D ) ) $.
    tgextalem1inag.ncol $e |- ( ph -> -. ( A e. ( B L C ) \/ B = C ) ) $.
    tgextalem1inag.ne $e |- ( ph -> C =/= D ) $.
    ${
      $d ph q $.  $d P q $.  $d I q $.  $d L q $.  $d K q $.  $d .- q $.
      $d G q $.  $d A q $.  $d B q $.  $d C q $.  $d D q $.
      $( The point obtained by reflecting ` B ` through the midpoint of ` A `
         and ` C ` lies inside the exterior angle ` <" A C D "> ` .  Proved by
         Pasch on the midpoint and the extension, turned into an in-angle
         statement with ~ isinagd and moved from ray ` C M ` to ray ` C A ` by
         ~ inaghl .  (Contributed by JAG, 12-Aug-2026.) $)
      tgextalem1inag $p |- ( ph -> ( ( ( pInvG ` G ) ` ( A ( midG ` G ) C ) ) `
          B ) ( inA ` G ) <" A C D "> ) $=
        ( vq cmid co cmir eqid ncolrot2 ncolcom ncolrot1 ncoltgdim2 midcl mircl
        cfv cv wcel cs3 cinag wbr cvv adantr cstrkg elexd simpl simprd wne wceq
        wa wn ioran sylib eqidd midcgr eqcomd simpr tgcgreq eqtr3d necon3bd mpd
        wo ex necomd axtgcgrrflx eqtrd midbtwn tgbtwncom neqned btwnlng1 simpld
        mirbtwn jca nelne2 syl mirne mircgr ncolne1 tgsas2 cgrane3 btwnhl1 orrd
        oacgr isinagd axtgpasch r19.29a btwnhl2 hlcomd hlid inaghl ) ABDGUFUPUG
        ZDEBFEGHICXKGUHUPZUPZUPZXNLNPAXKFXLGHJXMKCLMNOXLUIZQABDFGHKLMNQAFGHJBDC
        LONQRTSAFGHJCBDLONQSRTAFGHJBCDLONQRSTAFGHJCDBLONQSTRUCUJUKULZUMZRTUNZXM
        UIZSUOZXRTUAQAUEUQZXKEHUGURZYADXNHUGURZVJZXNXKDEUSGUTUPVAUEFAYAFURZVJZY
        DVJZXKDEFGHIVBXNYALNPYFXNFURZYDAYHYEXTVCVCZYFXKFURZYDAYJYEXRVCVCYFDFURZ
        YDAYKYETVCVCZYFEFURZYDAYMYEUAVCVCYGGVDYFGVDURZYDAYNYEQVCVCZVEYGAYEYFYDV
        FVGZYFXKDVHZYDAYQYEABDVIZVKZYQACBDJUGZURZVKZYSAUUAYRWBVKUUBYSVJXPUUAYRV
        LVMZVGZAYRXKDAXKDVIZYRAUUEVJZXKBDUUFXKDXKBFGHKLMNAYNUUEQVCAYJUUEXRVCZAY
        KUUETVCUUGABFURZUUERVCAXKDKUGZXKBKUGZVIUUEAUUJUUIABDXKFGHKLMNQXQRTAXKVN
        VOZVPVCAUUEVQZVRUULVSWCVTWAZVCVCYFEDVHZYDAUUNYEADEUDWDZVCVCYFXNDVHZYDAU
        UPYEADXNACBXKXNFDXKGHILNPQSRXRXTTXRABXKCDFXKXNGHKLMNQRXRSTXRXTABXKKUGZU
        UIDXKKUGZAUUQUUJUUIAFGHKBXKLMNQRXRWEUUKWFAUURUUIAFGHKDXKLMNQTXRWEVPWFAB
        XKCDFBXNGHKLNMQRXRSTRXTABDFGHKLMNQXQRTWGZAXNXKCFGHKLMNQXTXRSAXKCFXLGHJX
        MKLMNOXOQXRXSSWLZWHAYSXKBVHUUDAYRXKBAXKBVIZYRAUVAVJZXKBDAUVAVQZUVBXKBXK
        DFGHKLMNAYNUVAQVCAYJUVAXRVCZAUUHUVARVCUVDAYKUVATVCAUUJUUIVIUVAUUKVCUVCV
        RVSWCVTWAAXKYTURZUUBVJXKCVHAUVEUUBAFGHJBDXKLNOQRTXRABDUUDWIZUUSWJAUUBYS
        UUCWKWMXKCYTWNWOZUUMAXNXKAXKCFXLGHJXMKLMNOXOQXRXSSAXKCUVGWDWPWDXCAXKXNK
        UGXKCKUGAXKCFXLGHJXMKLMNOXOQXRXSSWQVPAFGHJBCDLNOQRSTUCWRWSWTWDZVCVCZYGY
        BYCYFYDVQZWKYGYADVIZYAXNDIUPVAZYGUVKVKZUVLYGUVMVJZDXNYAYAFGHILNPYGYKUVM
        YLVCYGYHUVMYIVCYGYEUVMYPVCZYGYNUVMYOVCUVOYGYCUVMYGYBYCUVJVGVCYGDXNVHUVM
        YGXNDUVIWDVCUVNYADYGUVMVQWIXAWCXBXDAFXKGHKDXNECUELMNQXTUASXRTUUTACDEFGH
        KLMNQSTUAUBWHXEXFRUAXTAXKBDFGHIVDLNPXRRTQABDXKEFGHILNPRTXRQUAUUSUVFUUMX
        GXHAEEDFGHILNPUAUATQUUOXIAXNXNDFGHILNPXTXTTQUVHXIXJ $.
    $}

    ${
      $( The non-strict exterior-angle bound, a checkpoint only. ~ tgmircgra
         gives the reflected copy of the interior angle, ~ tgextalem1inag puts
         that copy inside the exterior angle; ~ inaglea turns "inside" into
         ` leA ` and ~ leacgra1 transports the bound along the congruence
         (flipped with ~ cgracom ).  No new geometry.  This bound is
         deliberately too weak for ~ tgaas , whose contradiction branch already
         holds an angle congruence and so satisfies ` leA ` for free --
         strictness comes later, and only ~ tgexta is the exterior-angle
         theorem.  (Contributed by JAG, 12-Aug-2026.) $)
      tgextale $p |- ( ph -> <" C A B "> ( leA ` G ) <" A C D "> ) $=
        ( cmid cfv co cmir eqid ncoltgdim2 midcl mircl tgextalem1inag tgmircgra
        inaglea cgracom leacgra1 ) ABDCBDGUEUFUGGUHUFUFUFBFBDEGDHCILNPQRTABDGUE
        UFUGFGUHUFGHJBDGUEUFUGGUHUFUFKCLMNOGUHUFUIQABDFGHKLMNQAFGHJCDBLONQSTRUC
        UJRTUKBDGUEUFUGGUHUFUFUISULRTUATRSABDCBDGUEUFUGGUHUFUFUFFGHIELNPQRTABDG
        UEUFUGFGUHUFGHJBDGUEUFUGGUHUFUFKCLMNOGUHUFUIQABDFGHKLMNQAFGHJCDBLONQSTR
        UCUJRTUKBDGUEUFUGGUHUFUFUISULUAABCDEFGHIJKLMNOPQRSTUAUBUCUDUMUOADBCBFDC
        BDGUEUFUGGUHUFUFUFGHILNQPTRSRTABDGUEUFUGFGUHUFGHJBDGUEUFUGGUHUFUFKCLMNO
        GUHUFUIQABDFGHKLMNQAFGHJCDBLONQSTRUCUJRTUKBDGUEUFUGGUHUFUFUISULABCDFGHJ
        KLMNOQRSTUCUNUPUQ $.
    $}

    ${
      $( The midpoint-reflected point is not on the ray from ` C ` through
         ` D ` .  If it were, then -- ray ` C D ` being the extension of
         ` B C ` -- it would lie on line ` C B ` ; ~ mirln2 , the converse of
         the ~ mirln used in ~ tgextamirn , would put the midpoint of ` A ` and
         ` C ` on that line too; and the midpoint is collinear with ` A ` and
         ` C ` , so ` A ` would land on line ` C B ` , contradicting the
         triangle's non-collinearity. ` M =/= C ` comes from ~ ismidb /
         ~ mirinv / ~ mirne , not from ~ midbtwn .  (Contributed by JAG,
         12-Aug-2026.) $)
      tgextamirnhl $p |- ( ph -> -. D ( K ` C ) ( ( ( pInvG ` G ) ` ( A ( midG
          ` G ) C ) ) ` B ) ) $=
        ( cmid cfv co cmir wcel wn wceq wo wa ncolcom ioran sylib simpld cstrkg
        adantr ncoltgdim2 midcl midbtwn tgbtwncom btwncolg3 eqidd ismidb mpbird
        wbr eqid wne ncolne2 necomd eqeq1d mirinv bitrd necon3bid mpbid eqnetrd
        mirne neneqd olcnd simprd neqned tgelrnln tglinerflx2 mircl hlcomd hlln
        crn simpr tglinecom eleqtrd btwncolg2 tglineelsb2 eleqtrrd mirln2 mtand
        ) AECBDGUEUFUGGUHUFUFUFDIUFVHBDCJUGUIABDCJUGUIUJDCUKUJABDCJUGUIDCUKULUJ
        BDCJUGUIUJDCUKUJUMAFGHJCDBLONQSTRUCUNBDCJUGUIDCUKUOUPUQAECBDGUEUFUGGUHU
        FUFUFDIUFVHUMBDBDGUEUFUGJUGDCJUGAECBDGUEUFUGGUHUFUFUFDIUFVHUMBDBDGUEUFU
        GJUGUIDBDGUEUFUGUKAECBDGUEUFUGGUHUFUFUFDIUFVHUMFGHJDBDGUEUFUGBLONAGURUI
        ECBDGUEUFUGGUHUFUFUFDIUFVHQUSADFUIECBDGUEUFUGGUHUFUFUFDIUFVHTUSABDGUEUF
        UGFUIECBDGUEUFUGGUHUFUFUFDIUFVHABDFGHKLMNQAFGHJCDBLONQSTRUCUTRTVAUSABFU
        IECBDGUEUFUGGUHUFUFUFDIUFVHRUSABDGUEUFUGDBHUGUIECBDGUEUFUGGUHUFUFUFDIUF
        VHABBDGUEUFUGDFGHKLMNQRABDFGHKLMNQAFGHJCDBLONQSTRUCUTRTVATABDFGHKLMNQAF
        GHJCDBLONQSTRUCUTRTVBVCUSVDADBDGUEUFUGUKUJECBDGUEUFUGGUHUFUFUFDIUFVHADB
        DGUEUFUGADBBDGUEUFUGGUHUFUFUFBDGUEUFUGADBBDGUEUFUGGUHUFUFUFUKBDGUEUFUGB
        DGUEUFUGUKABDGUEUFUGVEABDFGUHUFGHBDGUEUFUGKLMNQAFGHJCDBLONQSTRUCUTRTGUH
        UFVIABDFGHKLMNQAFGHJCDBLONQSTRUCUTRTVAVFVGABDGUEUFUGBFGUHUFGHJBDGUEUFUG
        GUHUFUFKLMNOGUHUFVIQABDFGHKLMNQAFGHJCDBLONQSTRUCUTRTVABDGUEUFUGGUHUFUFV
        IRABDGUEUFUGBADBVJBDGUEUFUGBVJABDAFGHJBCDLNOQRSTUCVKVLADBBDGUEUFUGBADBU
        KBBDGUEUFUGGUHUFUFUFBUKBDGUEUFUGBUKADBBDGUEUFUGGUHUFUFUFBADBBDGUEUFUGGU
        HUFUFUFUKBDGUEUFUGBDGUEUFUGUKABDGUEUFUGVEABDFGUHUFGHBDGUEUFUGKLMNQAFGHJ
        CDBLONQSTRUCUTRTGUHUFVIABDFGHKLMNQAFGHJCDBLONQSTRUCUTRTVAVFVGVMABDGUEUF
        UGBFGUHUFGHJBDGUEUFUGGUHUFUFKLMNOGUHUFVIQABDFGHKLMNQAFGHJCDBLONQSTRUCUT
        RTVABDGUEUFUGGUHUFUFVIRVNVOVPVQVLVSVRVTUSWAAECBDGUEUFUGGUHUFUFUFDIUFVHU
        MFDCBDGUEUFUGGHJLNOAGURUIECBDGUEUFUGGUHUFUFUFDIUFVHQUSADFUIECBDGUEUFUGG
        UHUFUFUFDIUFVHTUSACFUIECBDGUEUFUGGUHUFUFUFDIUFVHSUSADCVJECBDGUEUFUGGUHU
        FUFUFDIUFVHADCABDCJUGUIUJDCUKUJABDCJUGUIDCUKULUJBDCJUGUIUJDCUKUJUMAFGHJ
        CDBLONQSTRUCUNBDCJUGUIDCUKUOUPWBWCUSABDGUEUFUGFUIECBDGUEUFUGGUHUFUFUFDI
        UFVHABDFGHKLMNQAFGHJCDBLONQSTRUCUTRTVAUSABDGUEUFUGDVJECBDGUEUFUGGUHUFUF
        UFDIUFVHADBDGUEUFUGADBBDGUEUFUGGUHUFUFUFBDGUEUFUGADBBDGUEUFUGGUHUFUFUFU
        KBDGUEUFUGBDGUEUFUGUKABDGUEUFUGVEABDFGUHUFGHBDGUEUFUGKLMNQAFGHJCDBLONQS
        TRUCUTRTGUHUFVIABDFGHKLMNQAFGHJCDBLONQSTRUCUTRTVAVFVGABDGUEUFUGBFGUHUFG
        HJBDGUEUFUGGUHUFUFKLMNOGUHUFVIQABDFGHKLMNQAFGHJCDBLONQSTRUCUTRTVABDGUEU
        FUGGUHUFUFVIRABDGUEUFUGBADBVJBDGUEUFUGBVJABDAFGHJBCDLNOQRSTUCVKVLADBBDG
        UEUFUGBADBUKBBDGUEUFUGGUHUFUFUFBUKBDGUEUFUGBUKADBBDGUEUFUGGUHUFUFUFBADB
        BDGUEUFUGGUHUFUFUFUKBDGUEUFUGBDGUEUFUGUKABDGUEUFUGVEABDFGUHUFGHBDGUEUFU
        GKLMNQAFGHJCDBLONQSTRUCUTRTGUHUFVIABDFGHKLMNQAFGHJCDBLONQSTRUCUTRTVAVFV
        GVMABDGUEUFUGBFGUHUFGHJBDGUEUFUGGUHUFUFKLMNOGUHUFVIQABDFGHKLMNQAFGHJCDB
        LONQSTRUCUTRTVABDGUEUFUGGUHUFUFVIRVNVOVPVQVLVSVRVLUSAECBDGUEUFUGGUHUFUF
        UFDIUFVHUMBDGUEUFUGCDCJUGFGUHUFGHJBDGUEUFUGGUHUFUFKLMNOGUHUFVIAGURUIECB
        DGUEUFUGGUHUFUFUFDIUFVHQUSBDGUEUFUGGUHUFUFVIADCJUGJWIUIECBDGUEUFUGGUHUF
        UFUFDIUFVHAFGHJDCLNOQTSADCABDCJUGUIUJDCUKUJABDCJUGUIDCUKULUJBDCJUGUIUJD
        CUKUJUMAFGHJCDBLONQSTRUCUNBDCJUGUIDCUKUOUPWBWCWDUSABDGUEUFUGFUIECBDGUEU
        FUGGUHUFUFUFDIUFVHABDFGHKLMNQAFGHJCDBLONQSTRUCUTRTVAUSACDCJUGUIECBDGUEU
        FUGGUHUFUFUFDIUFVHAFDCGHJLNOQTSADCABDCJUGUIUJDCUKUJABDCJUGUIDCUKULUJBDC
        JUGUIUJDCUKUJUMAFGHJCDBLONQSTRUCUNBDCJUGUIDCUKUOUPWBWCWEUSAECBDGUEUFUGG
        UHUFUFUFDIUFVHUMCBDGUEUFUGGUHUFUFUFDEJUGDCJUGAECBDGUEUFUGGUHUFUFUFDIUFV
        HUMCBDGUEUFUGGUHUFUFUFEDJUGDEJUGAECBDGUEUFUGGUHUFUFUFDIUFVHUMCBDGUEUFUG
        GUHUFUFUFEDFGHIJLNPACBDGUEUFUGGUHUFUFUFFUIECBDGUEUFUGGUHUFUFUFDIUFVHABD
        GUEUFUGFGUHUFGHJBDGUEUFUGGUHUFUFKCLMNOGUHUFVIQABDFGHKLMNQAFGHJCDBLONQST
        RUCUTRTVABDGUEUFUGGUHUFUFVISWFUSAEFUIECBDGUEUFUGGUHUFUFUFDIUFVHUAUSADFU
        IECBDGUEUFUGGUHUFUFUFDIUFVHTUSAGURUIECBDGUEUFUGGUHUFUFUFDIUFVHQUSOAECBD
        GUEUFUGGUHUFUFUFDIUFVHUMECBDGUEUFUGGUHUFUFUFDFGHIURLNPAEFUIECBDGUEUFUGG
        UHUFUFUFDIUFVHUAUSACBDGUEUFUGGUHUFUFUFFUIECBDGUEUFUGGUHUFUFUFDIUFVHABDG
        UEUFUGFGUHUFGHJBDGUEUFUGGUHUFUFKCLMNOGUHUFVIQABDFGHKLMNQAFGHJCDBLONQSTR
        UCUTRTVABDGUEUFUGGUHUFUFVISWFUSADFUIECBDGUEUFUGGUHUFUFUFDIUFVHTUSAGURUI
        ECBDGUEUFUGGUHUFUFUFDIUFVHQUSAECBDGUEUFUGGUHUFUFUFDIUFVHWJWGWHAECBDGUEU
        FUGGUHUFUFUFDIUFVHUMFEDGHJLNOAGURUIECBDGUEUFUGGUHUFUFUFDIUFVHQUSAEFUIEC
        BDGUEUFUGGUHUFUFUFDIUFVHUAUSADFUIECBDGUEUFUGGUHUFUFUFDIUFVHTUSAEDVJECBD
        GUEUFUGGUHUFUFUFDIUFVHADEUDVLUSWKWLADCJUGDEJUGUKECBDGUEUFUGGUHUFUFUFDIU
        FVHAFDCEGHJLNOQTSADCABDCJUGUIUJDCUKUJABDCJUGUIDCUKULUJBDCJUGUIUJDCUKUJU
        MAFGHJCDBLONQSTRUCUNBDCJUGUIDCUKUOUPWBWCUAADEUDVLAEDCJUGUIDCUKAFGHJDCEL
        ONQTSUAACDEFGHKLMNQSTUAUBVCWMABDCJUGUIUJDCUKUJABDCJUGUIDCUKULUJBDCJUGUI
        UJDCUKUJUMAFGHJCDBLONQSTRUCUNBDCJUGUIDCUKUOUPWBWAWNUSWOWPWNWOWQ $.
    $}

    ${
      $d ph x $.  $d P x $.  $d .- x $.  $d I x $.  $d L x $.  $d K x $.
      $d G x $.  $d A x $.  $d B x $.  $d C x $.  $d D x $.
      $( The reflected point and ` D ` lie on the same OPEN half-plane of line
         ` A C ` -- the fact ~ acopyeu requires and ` inA ` does not give.
         ~ tgextalem1inag puts the reflected point inside the exterior angle,
         which is non-strict: ~ isinag 's witness clause is
         ` ( x = C \/ x ( K `` C ) P ) ` , so a point inside an angle may sit
         on a boundary ray.  The ` x = C ` branch collapses to
         ` ( A e. ( C L D ) \/ C = D ) ` and is killed by ~ tgextancd ; the
         main branch is ~ tgextahpl , whose off-line input is ~ tgextamirn .
         The $d s are the mandatory ones ~ isinag carries for the witness
         variable.  (Contributed by JAG, 12-Aug-2026.) $)
      tgextahp $p |- ( ph -> ( ( ( pInvG ` G ) ` ( A ( midG ` G ) C ) ) ` B ) (
          ( hpG ` G ) ` ( A L C ) ) D ) $=
        ( vx cv co wcel wceq cmid cfv cmir wbr chpg wne w3a wrex tgextalem1inag
        wo wa cs3 cinag cstrkg eqid ncoltgdim2 midcl mircl isinag simprd adantr
        mpbid simpr simprrl eqeltrrd btwncolg2 wn tgextancd pm2.21dd tgextamirn
        simprl tgextahpl simprrr mpjaodan rexlimddv ) AUEUFBEHUGUHUEUFDUIUEUFCB
        DGUJUKUGGULUKUKUKDIUKUMUSUTCBDGUJUKUGGULUKUKUKEBDJUGGUNUKUKUMUEFABDUOED
        UOCBDGUJUKUGGULUKUKUKDUOUPUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUK
        UMUSUTUEFUQACBDGUJUKUGGULUKUKUKBDEVAGVBUKUMBDUOEDUOCBDGUJUKUGGULUKUKUKD
        UOUPUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSUTUEFUQUTABCDEFGHI
        JKLMNOPQRSTUAUBUCUDURAUEBDEFGHIVCCBDGUJUKUGGULUKUKUKLNPABDGUJUKUGFGULUK
        GHJBDGUJUKUGGULUKUKKCLMNOGULUKVDQABDFGHKLMNQAFGHJCDBLONQSTRUCVERTVFBDGU
        JUKUGGULUKUKVDSVGRTUAQVHVKVIAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGUL
        UKUKUKDIUKUMUSUTUTUTUEUFDUICBDGUJUKUGGULUKUKUKEBDJUGGUNUKUKUMUEUFCBDGUJ
        UKUGGULUKUKUKDIUKUMAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIU
        KUMUSUTUTUTUEUFDUIUTBDEJUGUHDEUIUSCBDGUJUKUGGULUKUKUKEBDJUGGUNUKUKUMAUE
        UFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSUTUTUTUEUFDUIUTFG
        HJDEBLONAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSUTUTUT
        GVCUHUEUFDUIAGVCUHUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKU
        MUSUTUTQVJVJAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSUT
        UTUTDFUHUEUFDUIADFUHUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIU
        KUMUSUTUTTVJVJAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUS
        UTUTUTEFUHUEUFDUIAEFUHUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKD
        IUKUMUSUTUTUAVJVJAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKU
        MUSUTUTUTBFUHUEUFDUIABFUHUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUK
        UKDIUKUMUSUTUTRVJVJAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIU
        KUMUSUTUTUTUEUFDUIUTUEUFDBEHUGAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGG
        ULUKUKUKDIUKUMUSUTUTUTUEUFDUIVLAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUG
        GULUKUKUKDIUKUMUSUTUTUTUEUFBEHUGUHUEUFDUIAUEUFFUHUEUFBEHUGUHUEUFDUIUEUF
        CBDGUJUKUGGULUKUKUKDIUKUMUSVMVJVNVOAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJ
        UKUGGULUKUKUKDIUKUMUSUTUTUTBDEJUGUHDEUIUSVPUEUFDUIABDEJUGUHDEUIUSVPUEUF
        FUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSUTUTABCDEFGHJKLMNOQ
        RSTUAUBUCUDVQVJVJVRAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIU
        KUMUSUTUTUTUEUFCBDGUJUKUGGULUKUKUKDIUKUMUTBDEFGHIJKCBDGUJUKUGGULUKUKUKU
        EUFLMNOPAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSUTUTUT
        GVCUHUEUFCBDGUJUKUGGULUKUKUKDIUKUMAGVCUHUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCB
        DGUJUKUGGULUKUKUKDIUKUMUSUTUTQVJVJAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJU
        KUGGULUKUKUKDIUKUMUSUTUTUTBFUHUEUFCBDGUJUKUGGULUKUKUKDIUKUMABFUHUEUFFUH
        UEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSUTUTRVJVJAUEUFFUHUEUFB
        EHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSUTUTUTDFUHUEUFCBDGUJUKUGGUL
        UKUKUKDIUKUMADFUHUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUM
        USUTUTTVJVJAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSUTU
        TUTEFUHUEUFCBDGUJUKUGGULUKUKUKDIUKUMAEFUHUEUFFUHUEUFBEHUGUHUEUFDUIUEUFC
        BDGUJUKUGGULUKUKUKDIUKUMUSUTUTUAVJVJAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGU
        JUKUGGULUKUKUKDIUKUMUSUTUTUTCBDGUJUKUGGULUKUKUKFUHUEUFCBDGUJUKUGGULUKUK
        UKDIUKUMACBDGUJUKUGGULUKUKUKFUHUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGG
        ULUKUKUKDIUKUMUSUTUTABDGUJUKUGFGULUKGHJBDGUJUKUGGULUKUKKCLMNOGULUKVDQAB
        DFGHKLMNQAFGHJCDBLONQSTRUCVERTVFBDGUJUKUGGULUKUKVDSVGVJVJAUEUFFUHUEUFBE
        HUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSUTUTUTUEUFFUHUEUFCBDGUJUKUGG
        ULUKUKUKDIUKUMAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUS
        UTVTVJAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSUTUTUTBD
        EJUGUHDEUIUSVPUEUFCBDGUJUKUGGULUKUKUKDIUKUMABDEJUGUHDEUIUSVPUEUFFUHUEUF
        BEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSUTUTABCDEFGHJKLMNOQRSTUAUB
        UCUDVQVJVJAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSUTUT
        UTCBDGUJUKUGGULUKUKUKBDJUGUHVPUEUFCBDGUJUKUGGULUKUKUKDIUKUMACBDGUJUKUGG
        ULUKUKUKBDJUGUHVPUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUM
        USUTUTABCDFGHJKLMNOQRSTUCVSVJVJAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUG
        GULUKUKUKDIUKUMUSUTUTUTUEUFBEHUGUHUEUFCBDGUJUKUGGULUKUKUKDIUKUMAUEUFFUH
        UEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSVMVJAUEUFFUHUEUFBEHUGU
        HUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSUTUTUTUEUFCBDGUJUKUGGULUKUKUKDIU
        KUMVLWAAUEUFFUHUEUFBEHUGUHUEUFDUIUEUFCBDGUJUKUGGULUKUKUKDIUKUMUSWBWCWD
        $.
    $}

    ${
      $d a b $.  $d a t $.  $d b t $.  $d u v $.  $d u w $.  $d v w $.
      $d u a $.  $d u b $.  $d u t $.  $d v a $.  $d v b $.  $d v t $.
      $d w a $.  $d w b $.  $d w t $.  $d ph u $.  $d ph v $.  $d ph w $.
      $d P u $.  $d P v $.  $d P w $.  $d I u $.  $d I v $.  $d I w $.
      $d L u $.  $d L v $.  $d L w $.  $d K u $.  $d K v $.  $d K w $.
      $d G u $.  $d G v $.  $d G w $.  $d A u $.  $d A v $.  $d A w $.
      $d B u $.  $d B v $.  $d B w $.  $d C u $.  $d C v $.  $d C w $.
      $d D u $.  $d D v $.  $d D w $.  $d .- u $.  $d .- v $.  $d .- w $.
      $d ph a $.  $d ph b $.  $d ph t $.  $d P a $.  $d P b $.  $d P t $.
      $d I a $.  $d I b $.  $d I t $.  $d L a $.  $d L b $.  $d L t $.
      $d K a $.  $d K b $.  $d K t $.  $d G a $.  $d G b $.  $d G t $.
      $d A a $.  $d A b $.  $d A t $.  $d B a $.  $d B b $.  $d B t $.
      $d C a $.  $d C b $.  $d C t $.  $d D a $.  $d D b $.  $d D t $.
      $d .- a $.  $d .- b $.  $d .- t $.
      $( The exterior angle is NOT congruent to the remote interior angle --
         the strictness ~ tgextale cannot give, and what ~ tgaas 's
         contradiction branch needs.  The exterior angle is ` <" A C D "> ` ,
         at the extension of ` B C ` beyond ` C ` .  The tail of GeoCoq's
         l11__41__aux , run through ~ acopyeu rather than
         conga__cop__or__out__ts : a congruent exterior angle would, by
         angle-construction uniqueness, put the midpoint-reflected point of
         ~ tgmircgra on the ray ` C D ` -- the two rays make congruent angles
         with the shared base ray ` C A ` and, by ~ tgextahp and ~ hpgid , lie
         on the same open half-plane of line ` A C ` -- which ~ tgextamirnhl
         forbids.  Both of ~ acopyeu 's non-collinearity hypotheses are
         discharged, not assumed: source side by rotating the triangle's own
         ncol , target side by ~ tgextancd .  (Contributed by JAG,
         12-Aug-2026.) $)
      tgextancgra $p |- ( ph -> -. <" C A B "> ( cgrA ` G ) <" A C D "> ) $=
        ( vt vu vv vw va vb cs3 ccgra cfv wbr cmid co cmir tgextamirnhl wa wcel
        cstrkg adantr wceq wo wn ncolrot1 tgextancd eqid ncoltgdim2 midcl mircl
        simpr tgmircgra chpg cv cdif wrex copab ncolne2 tgelrnln eleq1d anbi12d
        simpl simpll simplr oveq12d eleq12d cbvrexdva ioran sylib simpld necomd
        cbvopabv tglinerflx2 tglinecom eleqtrd tglineelsb2 mtand hpgid tgextahp
        wne acopyeu ) ADBCUKBDEUKGULUMUNECBDGUOUMUPGUQUMUMUMDIUMUNABCDEFGHIJKLM
        NOPQRSTUAUBUCUDURADBCUKBDEUKGULUMUNUSDBCBFDEGHIJKECBDGUOUMUPGUQUMUMUMLN
        MAGVAUTDBCUKBDEUKGULUMUNQVBADFUTDBCUKBDEUKGULUMUNTVBABFUTDBCUKBDEUKGULU
        MUNRVBACFUTDBCUKBDEUKGULUMUNSVBABFUTDBCUKBDEUKGULUMUNRVBADFUTDBCUKBDEUK
        GULUMUNTVBAEFUTDBCUKBDEUKGULUMUNUAVBOADBCJUPUTBCVCVDVEDBCUKBDEUKGULUMUN
        AFGHJDBCLONQTRSAFGHJCDBLONQSTRUCVFVFVBABDEJUPUTDEVCVDVEDBCUKBDEUKGULUMU
        NABCDEFGHJKLMNOQRSTUAUBUCUDVGVBAEFUTDBCUKBDEUKGULUMUNUAVBACBDGUOUMUPGUQ
        UMUMUMFUTDBCUKBDEUKGULUMUNABDGUOUMUPFGUQUMGHJBDGUOUMUPGUQUMUMKCLMNOGUQU
        MVHQABDFGHKLMNQAFGHJCDBLONQSTRUCVIRTVJBDGUOUMUPGUQUMUMVHSVKVBPADBCUKBDE
        UKGULUMUNVLADBCUKBDCBDGUOUMUPGUQUMUMUMUKGULUMUNDBCUKBDEUKGULUMUNABCDFGH
        JKLMNOQRSTUCVMVBAEEBDJUPGVNUMUMUNDBCUKBDEUKGULUMUNAUEEBDJUPFGHJUFVOFBDJ
        UPVPUTUGVOFBDJUPVPUTUSUHVOUFVOUGVOHUPUTUHBDJUPVQUSUFUGVRUIUJLNOQAFGHJBD
        LNOQRTAFGHJBCDLNOQRSTUCVSVTUAUFVOFBDJUPVPUTUGVOFBDJUPVPUTUSUHVOUFVOUGVO
        HUPUTUHBDJUPVQUSUIVOFBDJUPVPUTUJVOFBDJUPVPUTUSUEVOUIVOUJVOHUPUTUEBDJUPV
        QUSUFUGUIUJUFVOUIVOVCUGVOUJVOVCUSUFVOFBDJUPVPUTUGVOFBDJUPVPUTUSUIVOFBDJ
        UPVPUTUJVOFBDJUPVPUTUSUHVOUFVOUGVOHUPUTUHBDJUPVQUEVOUIVOUJVOHUPUTUEBDJU
        PVQUFVOUIVOVCUGVOUJVOVCUSUFVOFBDJUPVPUTUIVOFBDJUPVPUTUGVOFBDJUPVPUTUJVO
        FBDJUPVPUTUFVOUIVOVCUGVOUJVOVCUSUFVOUIVOFBDJUPVPUFVOUIVOVCUGVOUJVOVCWCW
        AUFVOUIVOVCUGVOUJVOVCUSUGVOUJVOFBDJUPVPUFVOUIVOVCUGVOUJVOVCVLWAWBUFVOUI
        VOVCUGVOUJVOVCUSUHVOUFVOUGVOHUPUTUEVOUIVOUJVOHUPUTUHUEBDJUPUFVOUIVOVCUG
        VOUJVOVCUSUHVOUEVOVCUSUHVOUEVOUFVOUGVOHUPUIVOUJVOHUPUFVOUIVOVCUGVOUJVOV
        CUSUHVOUEVOVCVLUFVOUIVOVCUGVOUJVOVCUSUHVOUEVOVCUSUFVOUIVOUGVOUJVOHUFVOU
        IVOVCUGVOUJVOVCUHVOUEVOVCWDUFVOUIVOVCUGVOUJVOVCUHVOUEVOVCWEWFWGWHWBWMAE
        BDJUPUTBDEJUPUTABDEJUPUTVEDEVCVEABDEJUPUTDEVCVDVEBDEJUPUTVEDEVCVEUSABCD
        EFGHJKLMNOQRSTUAUBUCUDVGBDEJUPUTDEVCWIWJWKAEBDJUPUTUSBDBJUPDEJUPABDBJUP
        UTEBDJUPUTAFDBGHJLNOQTRABDAFGHJBCDLNOQRSTUCVSWLWNVBAEBDJUPUTUSFDBEGHJLN
        OAGVAUTEBDJUPUTQVBADFUTEBDJUPUTTVBABFUTEBDJUPUTRVBADBXAEBDJUPUTABDAFGHJ
        BCDLNOQRSTUCVSWLVBAEFUTEBDJUPUTUAVBAEDXAEBDJUPUTADEUDWLVBAEBDJUPUTUSEBD
        JUPDBJUPAEBDJUPUTVLAEBDJUPUTUSFBDGHJLNOAGVAUTEBDJUPUTQVBABFUTEBDJUPUTRV
        BADFUTEBDJUPUTTVBABDXAEBDJUPUTAFGHJBCDLNOQRSTUCVSVBWOWPWQWPWRWSVBACBDGU
        OUMUPGUQUMUMUMEBDJUPGVNUMUMUNDBCUKBDEUKGULUMUNABCDEFGHIJKLMNOPQRSTUAUBU
        CUDWTVBXBWR $.
    $}
  $}

  ${
    tgextaoa.p $e |- P = ( Base ` G ) $.
    tgextaoa.m $e |- .- = ( dist ` G ) $.
    tgextaoa.i $e |- I = ( Itv ` G ) $.
    tgextaoa.k $e |- K = ( hlG ` G ) $.
    tgextaoa.g $e |- ( ph -> G e. TarskiG ) $.
    tgextaoa.a $e |- ( ph -> A e. P ) $.
    tgextaoa.b $e |- ( ph -> B e. P ) $.
    tgextaoa.c $e |- ( ph -> C e. P ) $.
    tgextaoa.d $e |- ( ph -> D e. P ) $.
    tgextaoa.e $e |- ( ph -> E e. P ) $.
    tgextaoa.ext $e |- ( ph -> C e. ( B I D ) ) $.
    tgextaoa.ext2 $e |- ( ph -> C e. ( A I E ) ) $.
    tgextaoa.cb $e |- ( ph -> C =/= B ) $.
    tgextaoa.ca $e |- ( ph -> C =/= A ) $.
    tgextaoa.dc $e |- ( ph -> D =/= C ) $.
    tgextaoa.ce $e |- ( ph -> C =/= E ) $.
    $( The two exterior angles at ` C ` are VERTICAL, hence congruent.  Ray
       ` C D ` is opposite ray ` C B ` and ray ` C E ` is opposite ray
       ` C A ` , so ` <" B C E "> ` and ` <" A C D "> ` have both legs flipped.
       One ~ sacgr (Schwabhaeuser 11.13, GeoCoq l11__13 ) does it in a single
       shot, because ~ sacgr flips the first slot of each side independently:
       the premise it wants is ` <" D C E "> ( cgrA `` G ) <" E C D "> ` , a
       bare angle reversal by ~ cgraswap , needing no non-collinearity at all.
       ~ oacgr (11.14) would prove the same thing from two supplements and is
       not used.  (Contributed by JAG, 12-Aug-2026.) $)
    tgextaoa $p |- ( ph -> <" B C E "> ( cgrA ` G ) <" A C D "> ) $=
      ( cgraswap tgbtwncom sacgr ) AEDGGFDEHIKCBLNMPTSUAUASTRQAEDGFHIJLNPOTSUAU
      FUGUHACDEFHIKLMNPRSTUBUIABDGFHIKLMNPQSUAUCUIUDUEUJ $.
  $}

  ${
    tgextalt1.p $e |- P = ( Base ` G ) $.
    tgextalt1.m $e |- .- = ( dist ` G ) $.
    tgextalt1.i $e |- I = ( Itv ` G ) $.
    tgextalt1.l $e |- L = ( LineG ` G ) $.
    tgextalt1.k $e |- K = ( hlG ` G ) $.
    tgextalt1.s $e |- .<_ = ( leA ` G ) $.
    tgextalt1.g $e |- ( ph -> G e. TarskiG ) $.
    tgextalt1.a $e |- ( ph -> A e. P ) $.
    tgextalt1.b $e |- ( ph -> B e. P ) $.
    tgextalt1.c $e |- ( ph -> C e. P ) $.
    tgextalt1.d $e |- ( ph -> D e. P ) $.
    tgextalt1.ext $e |- ( ph -> C e. ( B I D ) ) $.
    tgextalt1.ncol $e |- ( ph -> -. ( A e. ( B L C ) \/ B = C ) ) $.
    tgextalt1.ne $e |- ( ph -> C =/= D ) $.
    $( ~ tgexta 's FIRST conjunct, strict -- the remote interior angle at ` A `
       is strictly less than the exterior angle at ` C ` . ~ tgextale and
       ~ tgextancgra deliver both halves already, but stated about
       ` <" C A B "> ` ; ~ tgexta wants ` <" B A C "> ` , the same angle read
       backwards.  So this is ~ cgraswap plus two transports: ~ leacgra1 for
       the ` leA ` half, and ~ cgratr under ~ mtand for the negation -- if
       ` <" B A C "> ` were congruent to the exterior angle then so would
       ` <" C A B "> ` be, which ~ tgextancgra forbids.  (Contributed by JAG,
       12-Aug-2026.) $)
    tgextalt1 $p |- ( ph -> ( <" B A C "> .<_ <" A C D "> /\ -. <" B A C "> (
        cgrA ` G ) <" A C D "> ) ) $=
      ( cs3 wbr ccgra cfv cleag tgextale ncolne2 necomd cgraswap leacgra1 breqi
      wn ncolne1 sylibr tgextancgra cstrkg wcel adantr simpr cgratr mtand jca
      wa ) ACBDUGZBDEUGZKUHZVJVKGUIUJZUHZURAVJVKGUKUJZUHVLADBCBFBDEGCHDIMOQSUBT
      UATUBUCUATUBABCDEFGHIJLMNOPQSTUAUBUCUDUEUFULADBCFGHIMOSQUBTUAABDAFGHJBCDM
      OPSTUAUBUEUMUNAFGHJBCDMOPSTUAUBUEUSUOZUPVJVKKVORUQUTAVNDBCUGZVKVMUHABCDEF
      GHIJLMNOPQSTUAUBUCUDUEUFVAAVNVIDBCCFDBDGBHEIMOAGVBVCVNSVDQADFVCVNUBVDZABF
      VCVNTVDZACFVCVNUAVDZVTVSVRAVQVJVMUHVNVPVDVSVRAEFVCVNUCVDAVNVEVFVGVH $.
  $}

  ${
    tgextalt2.p $e |- P = ( Base ` G ) $.
    tgextalt2.m $e |- .- = ( dist ` G ) $.
    tgextalt2.i $e |- I = ( Itv ` G ) $.
    tgextalt2.l $e |- L = ( LineG ` G ) $.
    tgextalt2.k $e |- K = ( hlG ` G ) $.
    tgextalt2.s $e |- .<_ = ( leA ` G ) $.
    tgextalt2.g $e |- ( ph -> G e. TarskiG ) $.
    tgextalt2.a $e |- ( ph -> A e. P ) $.
    tgextalt2.b $e |- ( ph -> B e. P ) $.
    tgextalt2.c $e |- ( ph -> C e. P ) $.
    tgextalt2.d $e |- ( ph -> D e. P ) $.
    tgextalt2.e $e |- ( ph -> E e. P ) $.
    tgextalt2.ext $e |- ( ph -> C e. ( B I D ) ) $.
    tgextalt2.ext2 $e |- ( ph -> C e. ( A I E ) ) $.
    tgextalt2.ncol $e |- ( ph -> -. ( A e. ( B L C ) \/ B = C ) ) $.
    tgextalt2.ne $e |- ( ph -> C =/= D ) $.
    tgextalt2.ne2 $e |- ( ph -> C =/= E ) $.
    $( ~ tgexta 's SECOND conjunct, strict, at a supplied second extension
       point ` E ` .  This is NOT a permutation of the first conjunct: ` E ` is
       a new point, ` C ` between ` A ` and ` E ` , and ~ tgextale /
       ~ tgextancgra are applied a second time at the reconfigured triangle
       (the roles of ` A ` and ` B ` exchanged, exterior angle
       ` <" B C E "> ` ). ~ tgextaoa then identifies ` <" B C E "> ` with
       ` <" A C D "> ` as vertical angles, and the two halves are transported
       across that congruence -- ~ leacgra for ` leA ` , and ~ cgratr under
       ~ mtand for the negation, which ~ leacgra cannot move. ` E ` is
       existentially constructed by ~ tgexta , not here.  (Contributed by JAG,
       12-Aug-2026.) $)
    tgextalt2 $p |- ( ph -> ( <" A B C "> .<_ <" A C D "> /\ -. <" A B C "> (
        cgrA ` G ) <" A C D "> ) ) $=
      ( cs3 wbr ccgra cfv cleag ncolrot2 ncolcom ncolrot1 tgextale breqi sylibr
      wn ncolne1 necomd cgraswap ncolne2 tgextaoa leacgra tgextancgra wa cstrkg
      wcel adantr simpr cgratr cgracom mtand jca ) ABCDUKZBDEUKZLULVSVTHUMUNZUL
      ZVBADCBCFCDGHBIDJLBDENPRSTUCUBUAUBUCUEUAUBUCUAUCUDADCBUKZCDGUKZHUOUNZULWC
      WDLULACBDGFHIJKMNOPQRTUBUAUCUEUGAFHIKCBDNQPTUBUAUCAFHIKBCDNQPTUAUBUCAFHIK
      CDBNQPTUBUCUAUHUPUQURZUJUSWCWDLWESUTVAADCBFHIJNPTRUCUBUAACDAFHIKCDBNPQTUB
      UCUAAFHIKCDBNQPTUBUCUAUHURVCVDZABCAFHIKBCDNPQTUAUBUCUHVCVDVEZABCDEFGHIJMN
      OPRTUAUBUCUDUEUFUGWGABDAFHIKBCDNPQTUAUBUCUHVFVDADEUIVDUJVGZVHAWBWCWDWAULA
      CBDGFHIJKMNOPQRTUBUAUCUEUGWFUJVIAWBVJZDCBBFDDEHCIGJNPAHVKVLWBTVMZRADFVLWB
      UCVMZACFVLWBUBVMZABFVLWBUAVMZWNWLAEFVLWBUDVMZWJDCBBFDCDHBIEJNPWKRWLWMWNWN
      WMWLAWCVSWAULWBWHVMWNWLWOAWBVNVOWMWLAGFVLWBUEVMAVTWDWAULWBACDGBFDEHIJNPTR
      UBUCUEUAUCUDWIVPVMVOVQVR $.
  $}

  ${
  $( ` y ` is the second extension point, a proof-internal dummy: mandatory
     $d. $)
    $d ph y $.  $d P y $.  $d .- y $.  $d I y $.  $d L y $.  $d K y $.
    $d .<_ y $.  $d G y $.  $d A y $.  $d B y $.  $d C y $.  $d D y $.
    tgexta.p $e |- P = ( Base ` G ) $.
    tgexta.m $e |- .- = ( dist ` G ) $.
    tgexta.i $e |- I = ( Itv ` G ) $.
    tgexta.l $e |- L = ( LineG ` G ) $.
    tgexta.k $e |- K = ( hlG ` G ) $.
    tgexta.s $e |- .<_ = ( leA ` G ) $.
    tgexta.g $e |- ( ph -> G e. TarskiG ) $.
    tgexta.a $e |- ( ph -> A e. P ) $.
    tgexta.b $e |- ( ph -> B e. P ) $.
    tgexta.c $e |- ( ph -> C e. P ) $.
    tgexta.d $e |- ( ph -> D e. P ) $.
    tgexta.1 $e |- ( ph -> C e. ( B I D ) ) $.
    tgexta.2 $e |- ( ph -> -. ( A e. ( B L C ) \/ B = C ) ) $.
    tgexta.3 $e |- ( ph -> C =/= D ) $.
    $( The exterior-angle theorem, GeoCoq l11__41 -- BOTH remote interior
       angles of the triangle are STRICTLY less than the exterior angle at
       ` C ` .  There is no ltA in set.mm , so strictness is carried inline as
       ` leA ` together with the non-congruence; the pair is what ~ tgaas 's
       contradiction branch needs, since a bare ` leA ` conclusion is satisfied
       by a congruence and so contradicts nothing ( ~ tgextan records that the
       pair is usable).  The second conjunct is not a permutation of the first:
       ~ axtgsegcon builds a second extension point ` y ` beyond ` C ` on line
       ` A C ` , ~ tgextalt2 reruns the construction there, and the two
       exterior angles are identified as vertical by ~ tgextaoa .  (Contributed
       by JAG, 12-Aug-2026.) $)
    tgexta $p |- ( ph -> ( ( <" B A C "> .<_ <" A C D "> /\ -. <" B A C "> (
        cgrA ` G ) <" A C D "> ) /\ ( <" A B C "> .<_ <" A C D "> /\ -.
        <" A B C "> ( cgrA ` G ) <" A C D "> ) ) ) $=
      ( vy cs3 wbr ccgra cfv wn wa tgextalt1 cv wcel cstrkg adantr simpl simprd
      wceq simpr simpld wne eqcomd ncolne2 necomd tgcgrneq tgextalt2 axtgsegcon
      co wo r19.29a jca ) ACBDUHZBDEUHZKUIVOVPGUJUKZUIULUMBCDUHZVPKUIVRVPVQUIUL
      UMZABCDEFGHIJKLMNOPQRSTUAUBUCUDUEUFUNADBUGUOZHVKUPZDVTLVKZDBLVKZVAZUMZVSU
      GFAVTFUPZUMZWEUMZBCDEFVTGHIJKLMNOPQRWGGUQUPZWEAWIWFSURURZWGBFUPZWEAWKWFTU
      RURZWGCFUPZWEAWMWFUAURURWGDFUPZWEAWNWFUBURURZWGEFUPZWEAWPWFUCURURWHAWFWGW
      EUSUTZWGDCEHVKUPZWEAWRWFUDURURWHWAWDWGWEVBZVCWGBCDJVKUPCDVAVLULZWEAWTWFUE
      URURWGDEVDZWEAXAWFUFURURWHDBDVTFGHLMNOWJWOWLWOWQWHWBWCWHWAWDWSUTVEWGDBVDZ
      WEAXBWFABDAFGHJBCDMOPSTUAUBUEVFVGURURVHVIAUGDBFGHLBDMNOSTUBUBTVJVMVN $.
  $}

  ${
    tgextan.p $e |- P = ( Base ` G ) $.
    tgextan.m $e |- .- = ( dist ` G ) $.
    tgextan.i $e |- I = ( Itv ` G ) $.
    tgextan.l $e |- L = ( LineG ` G ) $.
    tgextan.k $e |- K = ( hlG ` G ) $.
    tgextan.s $e |- .<_ = ( leA ` G ) $.
    tgextan.g $e |- ( ph -> G e. TarskiG ) $.
    tgextan.a $e |- ( ph -> A e. P ) $.
    tgextan.b $e |- ( ph -> B e. P ) $.
    tgextan.c $e |- ( ph -> C e. P ) $.
    tgextan.d $e |- ( ph -> D e. P ) $.
    tgextan.1 $e |- ( ph -> C e. ( B I D ) ) $.
    tgextan.2 $e |- ( ph -> -. ( A e. ( B L C ) \/ B = C ) ) $.
    tgextan.3 $e |- ( ph -> C =/= D ) $.
    tgextan.cgr $e |- ( ph -> <" A B C "> ( cgrA ` G ) <" A C D "> ) $.
    $( ~ tgexta 's strictness can be used -- a remote interior angle congruent
       to the exterior angle is contradictory, so anything follows.  This is
       the shape ~ tgaasexc consumes: that branch holds an angle congruence and
       must close on it, which the non-strict ` leA ` -only form of ~ tgexta
       could never let it do.  (Contributed by JAG, 12-Aug-2026.) $)
    tgextan $p |- ( ph -> ps ) $=
      ( cs3 ccgra cfv wbr wn wa tgexta simprd pm2.21dd ) ACDEUIZCEFUIZHUJUKZULZ
      BUHAURUSLULZVAUMZADCEUIZUSLULVDUSUTULUMUNVBVCUNACDEFGHIJKLMNOPQRSTUAUBUCU
      DUEUFUGUOUPUPUQ $.
  $}


$( The AAS assembly proper.  ~ tgaas1 reduces AAS to SAS by proving
   the side included between the two given angles congruent; everything from
   here to ~ tgaas1 exists to prove that one equality, by ruling out
   ` ( B .- C ) =/= ( E .- F ) ` with the exterior-angle theorem ~ tgextan .

   Nowhere is the third angle congruence
   ` <" C A B "> ( cgrA `` G ) <" F D E "> ` derived from the two given
   ones: that inference is the angle-sum theorem and is false in absolute
   geometry. $)

  ${
    tgaasncol.p $e |- P = ( Base ` G ) $.
    tgaasncol.i $e |- I = ( Itv ` G ) $.
    tgaasncol.l $e |- L = ( LineG ` G ) $.
    tgaasncol.g $e |- ( ph -> G e. TarskiG ) $.
    tgaasncol.x $e |- ( ph -> X e. P ) $.
    tgaasncol.y $e |- ( ph -> Y e. P ) $.
    tgaasncol.z $e |- ( ph -> Z e. P ) $.
    tgaasncol.w $e |- ( ph -> W e. P ) $.
    tgaasncol.1 $e |- ( ph -> -. ( X e. ( Y L Z ) \/ Y = Z ) ) $.
    tgaasncol.2 $e |- ( ph -> ( W e. ( Z L Y ) \/ Z = Y ) ) $.
    tgaasncol.3 $e |- ( ph -> W =/= Z ) $.
    $( Slide a non-collinearity along the line it is off: if ` X ` is off line
       ` Y Z ` and ` W ` is a point of that line other than ` Z ` , then ` X `
       is off line ` Z W ` too.  Lines ` Z Y ` and ` Z W ` coincide
       ( ~ tglineeltr ), which is what the exterior-angle hypothesis of
       ~ tgaasexc needs at the moving point.  (Contributed by JAG,
       12-Aug-2026.) $)
    tgaasncol $p |- ( ph -> -. ( X e. ( Z L W ) \/ Z = W ) ) $=
      ( co wcel wceq wo ncolcom wa cstrkg adantr ncolrot1 ncolne1 necomd neneqd
      wne olcnd simpr tglineeltr orcd mtand ) AGIFEUAUBZIFUCZUDZGIHEUAZUBZIHUCZ
      UDABCDEHIGJLKMOPNRUEAVAUFZVCVDVEBIHGFCDEJKLACUGUBVAMUHAIBUBVAPUHAHBUBVAOU
      HAIHUMVAAHIABCDEHIGJKLMOPNABCDEHIGJLKMOPNRUIUJUKZUHAFBUBVAQUHAFIUMVATUHZA
      FVBUBZVAAVHVDSAIHVFULUNUHAGBUBVANUHVEUSUTAVAUOVEIFVEFIVGUKULUNUPUQUR $.
  $}

  ${
    tgaasexc.p $e |- P = ( Base ` G ) $.
    tgaasexc.m $e |- .- = ( dist ` G ) $.
    tgaasexc.i $e |- I = ( Itv ` G ) $.
    tgaasexc.l $e |- L = ( LineG ` G ) $.
    tgaasexc.g $e |- ( ph -> G e. TarskiG ) $.
    tgaasexc.d $e |- ( ph -> D e. P ) $.
    tgaasexc.e $e |- ( ph -> E e. P ) $.
    tgaasexc.s $e |- ( ph -> S e. P ) $.
    tgaasexc.t $e |- ( ph -> T e. P ) $.
    tgaasexc.1 $e |- ( ph -> -. ( D e. ( E L T ) \/ E = T ) ) $.
    tgaasexc.2 $e |- ( ph -> S e. ( E I T ) ) $.
    tgaasexc.3 $e |- ( ph -> S =/= E ) $.
    tgaasexc.4 $e |- ( ph -> S =/= T ) $.
    tgaasexc.5 $e
    |- ( ph -> <" D T E "> ( cgrA ` G ) <" D S E "> ) $.
    $( The contradiction branch of AAS, stated once for both orders of the two
       candidate points. ` S ` lies strictly between ` E ` and ` T ` , and
       ` D ` is off the line, so ` <" D S E "> ` is an exterior angle of
       triangle ` D T S ` and is STRICTLY greater than the remote interior
       angle at ` T ` -- while the hypothesis says the two are congruent.
       ~ tgextan turns that into anything.  (Contributed by JAG,
       12-Aug-2026.) $)
    tgaasexc $p |- ( ph -> ps ) $=
      ( chlg cfv cleag eqid tgbtwncom btwncolg1 ncolne2 ncolrot1 ncolne1 necomd
      tgaasncol cgraid btwnhl1 cgrahl2 cgracom cgratr tgextan ) ABCFEGDHIHUFUGZ
      JHUHUGZKLMNOVCUIZVDUIPQTSRAGEFDHIKLMNPRSTUBUJZADHIJECGFLNOPQRTSUAADHIJFGE
      LONPTRSVFUKUDUPUCACFECDEFGHCIGVCLNPVEQTSQTRACFGCDFEHIVCLNPVEQTRQTSACFGCDF
      GHIVCELNVEPQTRQTRACFGDHIVCLNPVEQTRADHIJCGFLNOPQRTUAULAGFADHIJGFCLNOPRTQAD
      HIJGFCLONPRTQUAUMUNUOZUQSAFGECDHIVCLNVETRSPQVFVGUDURUSUTQSRUEVAVB $.
  $}

  ${
    tgaasne.p $e |- P = ( Base ` G ) $.
    tgaasne.m $e |- .- = ( dist ` G ) $.
    tgaasne.i $e |- I = ( Itv ` G ) $.
    tgaasne.l $e |- L = ( LineG ` G ) $.
    tgaasne.k $e |- K = ( hlG ` G ) $.
    tgaasne.g $e |- ( ph -> G e. TarskiG ) $.
    tgaasne.d $e |- ( ph -> D e. P ) $.
    tgaasne.e $e |- ( ph -> E e. P ) $.
    tgaasne.f $e |- ( ph -> F e. P ) $.
    tgaasne.h $e |- ( ph -> H e. P ) $.
    tgaasne.1 $e |- ( ph -> -. ( D e. ( E L F ) \/ E = F ) ) $.
    tgaasne.2 $e |- ( ph -> H ( K ` E ) F ) $.
    tgaasne.3 $e |- ( ph -> F =/= H ) $.
    tgaasne.4 $e
    |- ( ph -> <" D F E "> ( cgrA ` G ) <" D H E "> ) $.
    $( Two DISTINCT points ` F ` and ` H ` on one half-line from ` E ` ,
       subtending congruent angles at a point ` D ` off the line, are
       contradictory. ~ ishlg unfolds the half-line to "one of them is strictly
       between ` E ` and the other" -- both sub-branches are proved, each by
       ~ tgaasexc on its own triangle, and they are not permutations of one
       another: the second needs the non-collinearity transported to line
       ` E H ` by ~ cgrancol .  (Contributed by JAG, 12-Aug-2026.) $)
    tgaasne $p |- ( ph -> ps ) $=
      ( co wcel wa cstrkg adantr wo wn simpr wne cfv wbr w3a ishlg mpbid simp1d
      wceq necomd cs3 ccgra tgaasexc cgraswaplr cgrancol simp2d simp3d mpjaodan
      cgracom ) AHEFIUGUHBFEHIUGUHAHEFIUGUHUIBCDHFEGIKLMNOPAGUJUHHEFIUGUHRUKACD
      UHHEFIUGUHSUKAEDUHHEFIUGUHTUKAHDUHHEFIUGUHUBUKAFDUHHEFIUGUHUAUKACEFKUGUHE
      FVBULUMHEFIUGUHUCUKAHEFIUGUHUNAHEUOHEFIUGUHAHEUOFEUOHEFIUGUHFEHIUGUHULAHF
      EJUPUQHEUOFEUOHEFIUGUHFEHIUGUHULURUDAHFEDGIJUJMOQUBUATRUSUTVAUKAHFUOHEFIU
      GUHAFHUEVCUKACFEVDCHEVDGVEUPUQHEFIUGUHUFUKVFAFEHIUGUHUIBCDFHEGIKLMNOPAGUJ
      UHFEHIUGUHRUKACDUHFEHIUGUHSUKAEDUHFEHIUGUHTUKAFDUHFEHIUGUHUAUKAHDUHFEHIUG
      UHUBUKACEHKUGUHEHVBULUMFEHIUGUHAEFCEDHCGIKLMONRTUASTUBSACFECDHEGILMONRSUA
      TSUBTUFVGPUCVHUKAFEHIUGUHUNAFEUOFEHIUGUHAHEUOFEUOHEFIUGUHFEHIUGUHULAHFEJU
      PUQHEUOFEUOHEFIUGUHFEHIUGUHULURUDAHFEDGIJUJMOQUBUATRUSUTVIUKAFHUOFEHIUGUH
      UEUKACHEVDCFEVDGVEUPUQFEHIUGUHACFECDHEGIJMORQSUATSUBTUFVLUKVFAHEUOFEUOHEF
      IUGUHFEHIUGUHULAHFEJUPUQHEUOFEUOHEFIUGUHFEHIUGUHULURUDAHFEDGIJUJMOQUBUATR
      USUTVJVK $.
  $}

  ${
    tgaascgra.p $e |- P = ( Base ` G ) $.
    tgaascgra.m $e |- .- = ( dist ` G ) $.
    tgaascgra.i $e |- I = ( Itv ` G ) $.
    tgaascgra.l $e |- L = ( LineG ` G ) $.
    tgaascgra.k $e |- K = ( hlG ` G ) $.
    tgaascgra.g $e |- ( ph -> G e. TarskiG ) $.
    tgaascgra.a $e |- ( ph -> A e. P ) $.
    tgaascgra.b $e |- ( ph -> B e. P ) $.
    tgaascgra.c $e |- ( ph -> C e. P ) $.
    tgaascgra.d $e |- ( ph -> D e. P ) $.
    tgaascgra.e $e |- ( ph -> E e. P ) $.
    tgaascgra.f $e |- ( ph -> F e. P ) $.
    tgaascgra.h $e |- ( ph -> H e. P ) $.
    tgaascgra.ncol $e |- ( ph -> -. ( C e. ( A L B ) \/ A = B ) ) $.
    tgaascgra.1 $e |- ( ph -> ( A .- B ) = ( D .- E ) ) $.
    tgaascgra.2 $e
    |- ( ph -> <" A B C "> ( cgrA ` G ) <" D E F "> ) $.
    tgaascgra.3 $e
    |- ( ph -> <" B C A "> ( cgrA ` G ) <" E F D "> ) $.
    tgaascgra.4 $e |- ( ph -> H ( K ` E ) F ) $.
    tgaascgra.5 $e |- ( ph -> ( E .- H ) = ( B .- C ) ) $.
    ${
      $( The comparison triangle of the AAS route: with ` H ` placed on ray
         ` E F ` at distance ` B C ` from ` E ` , the triangle ` D E H ` is
         congruent to ` A B C ` ( ~ cgrahl2 then ~ tgsas ), so its angle at
         ` H ` can be read off ( ~ cgrcgra ) and matched against the given
         angle at ` F ` .  The result is the angle congruence the case split of
         ~ tgaas1h consumes.  (Contributed by JAG, 12-Aug-2026.) $)
      tgaascgra $p |- ( ph -> <" D F E "> ( cgrA ` G ) <" D H E "> ) $=
        ( cgracom tgbcne tgacne necomd ccgrg cfv eqid co eqcomd tgsas cgr3simp3
        cgrahl2 trgcgr cgrcgra cgratr cgraswaplr ) AGHEGFJEIKNOQPTUEUFUDUEUGUDA
        GHECFJDBIGKELOQTSUEUFUDUBUCUAACDBGFHEIKLOQTSUBUCUAUEUFUDUKUNUEUGUDACDBG
        FJEIKLOQTSUBUCUAUEUGUDABCDFIKMOQRTUAUBUCUHUOABDABCDFIKMOQRTUAUBUCUHUPUQ
        ACDBGFIURUSZJEINOPVJUTZTUBUCUAUEUGUDAGJNVACDNVAUMVBZABCDEFVJGJIKNOPQVKT
        UAUBUCUDUEUGABCDEFGJIKNOPQTUAUBUCUDUEUGUIABCDEFGHIKLJOQSTUAUBUCUDUEUFUJ
        UGULVEVLVCVDUIVFVGVHVI $.
    $}

    ${
      $( ~ tgaas1 with the constructed point ` H ` still explicit: the case
         split on ` F = H ` .  Equal, and the side equality is a substitution;
         distinct, and ~ tgaasne closes the branch.  BOTH branches are proved
         -- assuming ` F = H ` would be assuming the theorem.  (Contributed by
         JAG, 12-Aug-2026.) $)
      tgaas1h $p |- ( ph -> ( B .- C ) = ( E .- F ) ) $=
        ( co wceq wa eqcomd adantr simpr oveq2d eqtrd wne cstrkg wo wn cgrancol
        wcel ncolrot1 cfv wbr cs3 ccgra tgaascgra tgaasne pm2.61dane ) ACDNUNGH
        NUNUOHJAHJUOUPCDNUNGJNUNGHNUNACDNUNGJNUNUOHJUOAGJNUNCDNUNUMUQURAHJUOUPG
        HNUNGJNUNAHJUOUPHJGNAHJUOUSUTUQVAAHJVBUPCDNUNGHNUNUOEFGHIJKLMNOPQRSAIVC
        VGHJVBTURAEFVGHJVBUDURAGFVGHJVBUEURAHFVGHJVBUFURAJFVGHJVBUGURAEGHMUNVGG
        HUOVDVEHJVBAFIKMEGHORQTUDUEUFABCDEFGHIKMNOQPTUAUBUCUDUEUFUJRUHVFVHURAJH
        GLVIVJHJVBULURAHJVBUSAEHGVKEJGVKIVLVIVJHJVBABCDEFGHIJKLMNOPQRSTUAUBUCUD
        UEUFUGUHUIUJUKULUMVMURVNVO $.
    $}
  $}

  ${
  $( ` x ` is the point copied onto ray ` E F ` , a proof-internal dummy of
     ~ tgaas1 : mandatory $d. $)
    $d ph x $.  $d P x $.  $d .- x $.  $d I x $.  $d L x $.  $d G x $.
    $d A x $.  $d B x $.  $d C x $.  $d D x $.  $d E x $.  $d F x $.
    tgaas1.p $e |- P = ( Base ` G ) $.
    tgaas1.m $e |- .- = ( dist ` G ) $.
    tgaas1.i $e |- I = ( Itv ` G ) $.
    tgaas1.l $e |- L = ( LineG ` G ) $.
    tgaas1.g $e |- ( ph -> G e. TarskiG ) $.
    tgaas1.a $e |- ( ph -> A e. P ) $.
    tgaas1.b $e |- ( ph -> B e. P ) $.
    tgaas1.c $e |- ( ph -> C e. P ) $.
    tgaas1.d $e |- ( ph -> D e. P ) $.
    tgaas1.e $e |- ( ph -> E e. P ) $.
    tgaas1.f $e |- ( ph -> F e. P ) $.
    tgaas1.ncol $e |- ( ph -> -. ( C e. ( A L B ) \/ A = B ) ) $.
    tgaas1.1 $e |- ( ph -> ( A .- B ) = ( D .- E ) ) $.
    tgaas1.2 $e |- ( ph -> <" A B C "> ( cgrA ` G ) <" D E F "> ) $.
    tgaas1.3 $e |- ( ph -> <" B C A "> ( cgrA ` G ) <" E F D "> ) $.
    $( Under the AAS hypotheses, the side included between the two given angles
       is congruent.  This is the whole content of AAS: ~ tgaas simply packages
       it with SAS ( ~ tgsas ).  The point copied onto ray ` E F ` by
       ~ tgaascgra is eliminated here.  (Contributed by JAG, 12-Aug-2026.) $)
    tgaas1 $p |- ( ph -> ( B .- C ) = ( E .- F ) ) $=
      ( vx cv chlg cfv wbr co wceq wa wcel cstrkg adantr simpl simprd wo wn cs3
      eqid ccgra simpr simpld tgaas1h cgrancol tgbcne necomd hlcgrex r19.29a )
      AUHUIHGIUJUKUKULGUHUILUMCDLUMUNUOCDLUMGHLUMUNUHFAUHUIFUPUOUHUIHGIUJUKUKUL
      GUHUILUMCDLUMUNUOUOBCDEFGHIUHUIJIUJUKKLMNOPIUJUKVDAUHUIFUPUOIUQUPUHUIHGIU
      JUKUKULGUHUILUMCDLUMUNUOAIUQUPUHUIFUPQURURAUHUIFUPUOBFUPUHUIHGIUJUKUKULGU
      HUILUMCDLUMUNUOABFUPUHUIFUPRURURAUHUIFUPUOCFUPUHUIHGIUJUKUKULGUHUILUMCDLU
      MUNUOACFUPUHUIFUPSURURAUHUIFUPUODFUPUHUIHGIUJUKUKULGUHUILUMCDLUMUNUOADFUP
      UHUIFUPTURURAUHUIFUPUOEFUPUHUIHGIUJUKUKULGUHUILUMCDLUMUNUOAEFUPUHUIFUPUAU
      RURAUHUIFUPUOGFUPUHUIHGIUJUKUKULGUHUILUMCDLUMUNUOAGFUPUHUIFUPUBURURAUHUIF
      UPUOHFUPUHUIHGIUJUKUKULGUHUILUMCDLUMUNUOAHFUPUHUIFUPUCURURAUHUIFUPUOUHUIH
      GIUJUKUKULGUHUILUMCDLUMUNUOUOAUHUIFUPAUHUIFUPUOUHUIHGIUJUKUKULGUHUILUMCDL
      UMUNUOUSUTAUHUIFUPUODBCKUMUPBCUNVAVBUHUIHGIUJUKUKULGUHUILUMCDLUMUNUOADBCK
      UMUPBCUNVAVBUHUIFUPUDURURAUHUIFUPUOBCLUMEGLUMUNUHUIHGIUJUKUKULGUHUILUMCDL
      UMUNUOABCLUMEGLUMUNUHUIFUPUEURURAUHUIFUPUOBCDVCEGHVCIVEUKULUHUIHGIUJUKUKU
      LGUHUILUMCDLUMUNUOABCDVCEGHVCIVEUKULUHUIFUPUFURURAUHUIFUPUOCDBVCGHEVCIVEU
      KULUHUIHGIUJUKUKULGUHUILUMCDLUMUNUOACDBVCGHEVCIVEUKULUHUIFUPUGURURAUHUIFU
      PUOUHUIHGIUJUKUKULGUHUILUMCDLUMUNUOUOUHUIHGIUJUKUKULGUHUILUMCDLUMUNAUHUIF
      UPUOUHUIHGIUJUKUKULGUHUILUMCDLUMUNUOVFVGAUHUIFUPUOUHUIHGIUJUKUKULGUHUILUM
      CDLUMUNUOUOUHUIHGIUJUKUKULGUHUILUMCDLUMUNAUHUIFUPUOUHUIHGIUJUKUKULGUHUILU
      MCDLUMUNUOVFUTVHAUHGCDHFIJIUJUKLMOIUJUKVDUBSTQUCNAGHAEGHFIJKMOPQUAUBUCABC
      DEFGHIJKLMONQRSTUAUBUCUFPUDVIVJVKABCDFIJKMOPQRSTUDVJVLVM $.

    $( Angle-angle-side: two triangles with two congruent angles and a
       congruent side not included between them are congruent.  The side
       included between the two angles is congruent by ~ tgaas1 , which reduces
       the theorem to SAS ( ~ tgsas ).  (Contributed by JAG, 12-Aug-2026.) $)
    tgaas $p |- ( ph -> <" A B C "> ( cgrG ` G ) <" D E F "> ) $=
      ( tgaas1 tgsas ) ABCDEFGHIJLMNOQRSTUAUBUCUEUFABCDEFGHIJKLMNOPQRSTUAUBUCUD
      UEUFUGUHUI $.
  $}


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Morley's trisector theorem
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  $( The sine of the argument of a nonzero complex number ` A ` is the
     imaginary part of the unit vector ` ( A / ( abs `` A ) ) ` .  The argument
     is written ` ( Im `` ( log `` A ) ) ` , as in ~ efiarg .  (Contributed by
     JAG, 13-Oct-2026.) $)
  sinarg $p |- ( ( A e. CC /\ A =/= 0 ) -> ( sin ` ( Im ` ( log ` A ) ) )
      = ( Im ` ( A / ( abs ` A ) ) ) ) $=
    ( cc wcel cc0 wne wa clog cfv csin ci cmul co ce cabs cdiv wceq logcl imcld
    cim cr resinval syl efiarg fveq2d eqtrd ) ABCADEFAGHSHIHJAGHSHKLMHSHAANHOLS
    HABCADEFAGHSHTCAGHSHIHJAGHSHKLMHSHPABCADEFAGHAQRAGHSHUAUBABCADEFJAGHSHKLMHA
    ANHOLSAUCUDUE $.

  $( Division by a nonzero complex number ` A ` is multiplication by its
     conjugate followed by division by the square of its absolute value.
     (Contributed by JAG, 13-Oct-2026.) $)
  divcjabs2 $p |- ( ( ( A e. CC /\ A =/= 0 ) /\ B e. CC ) -> ( B / A )
      = ( ( ( * ` A ) x. B ) / ( ( abs ` A ) ^ 2 ) ) ) $=
    ( cc wcel cc0 wne wa ccj cmul co cdiv cabs c2 cexp simpr simpll cjcld simpl
    cfv simprd cjne0d divcan5d absvalsqd mulcomd eqtrd eqcomd oveq2d eqtr3d ) A
    CDAEFGBCDGAHSBIJAHSAIJKJBAKJAHSBIJALSMNJKJACDAEFGBCDGBAAHSACDAEFGBCDOACDAEF
    BCDPACDAEFGBCDGAACDAEFBCDPQACDAEFGBCDGACDAEFACDAEFGBCDRTACDAEFGBCDGAACDAEFB
    CDPACDAEFGBCDGACDAEFACDAEFGBCDRTUAUBACDAEFGBCDGAHSAIJALSMNJAHSBIJKACDAEFGBC
    DGALSMNJAHSAIJACDAEFGBCDGALSMNJAAHSIJAHSAIJACDAEFGBCDGAACDAEFBCDPUCACDAEFGB
    CDGAAHSACDAEFBCDPACDAEFGBCDGAACDAEFBCDPQUDUEUFUGUH $.

  $( The imaginary part of a quotient ` ( B / A ) ` of complex numbers is the
     imaginary part of ` ( ( * `` A ) x. B ) ` divided by the square of the
     absolute value of ` A ` .  See ~ divcjabs2 .  (Contributed by JAG,
     13-Oct-2026.) $)
  imdivcjabs2 $p |- ( ( ( A e. CC /\ A =/= 0 ) /\ B e. CC )
      -> ( Im ` ( B / A ) )
      = ( ( Im ` ( ( * ` A ) x. B ) ) / ( ( abs ` A ) ^ 2 ) ) ) $=
    ( cc wcel cc0 wne wa cdiv co cim cfv ccj cmul cabs c2 cexp divcjabs2 fveq2d
    simpll abscld resqcld cjcld simpr mulcld simpl simprd wb recnd sqne0 mpbird
    absne0d syl imdivd eqtrd ) ACDAEFGBCDGBAHIJKALKBMIANKOPIHIJKALKBMIJKANKOPIH
    IACDAEFGBCDGBAHIALKBMIANKOPIHIJABQRACDAEFGBCDGANKOPIALKBMIACDAEFGBCDGANKACD
    AEFGBCDGAACDAEFBCDSTUAACDAEFGBCDGALKBACDAEFGBCDGAACDAEFBCDSUBACDAEFGBCDUCUD
    ACDAEFGBCDGANKOPIEFANKEFACDAEFGBCDGAACDAEFBCDSACDAEFGBCDGACDAEFACDAEFGBCDUE
    UFUKACDAEFGBCDGANKCDANKOPIEFANKEFUGACDAEFGBCDGANKACDAEFGBCDGAACDAEFBCDSTUHA
    NKUIULUJUMUN $.

  $( The imaginary part of ` ( ( * `` A ) x. B ) ` is the determinant of the
     real and imaginary parts of ` A ` and ` B ` , that is, twice the signed
     area of the triangle with vertices ` 0 ` , ` A ` and ` B ` .  (Contributed
     by JAG, 13-Oct-2026.) $)
  imcjmul $p |- ( ( A e. CC /\ B e. CC ) -> ( Im ` ( ( * ` A ) x. B ) )
      = ( ( ( Re ` A ) x. ( Im ` B ) ) - ( ( Im ` A ) x. ( Re ` B ) ) ) ) $=
    ( cc wcel wa ccj cfv cmul co cim cre caddc wceq simpl simpr syl imcld recnd
    cneg recld cmin cjcld immul recj oveq1d imcj mulneg1d eqtrd oveq12d negsubd
    jca mulcld ) ACDBCDEAFGBHIJGAFGKGBJGHIAFGJGBKGHILIAKGBJGHIAJGBKGHIUAIACDBCD
    EAFGCDBCDEAFGBHIJGAFGKGBJGHIAFGJGBKGHILIMACDBCDEAFGCDBCDACDBCDEAACDBCDNUBAC
    DBCDOUKAFGBUCPACDBCDEAFGKGBJGHIAFGJGBKGHILIAKGBJGHIAJGBKGHISLIAKGBJGHIAJGBK
    GHIUAIACDBCDEAFGKGBJGHIAKGBJGHIAFGJGBKGHIAJGBKGHISLACDBCDEAFGKGAKGBJGHACDBC
    DEACDAFGKGAKGMACDBCDNAUDPUEACDBCDEAFGJGBKGHIAJGSBKGHIAJGBKGHISACDBCDEAFGJGA
    JGSBKGHACDBCDEACDAFGJGAJGSMACDBCDNAUFPUEACDBCDEAJGBKGACDBCDEAJGACDBCDEAACDB
    CDNQRACDBCDEBKGACDBCDEBACDBCDOTRUGUHUIACDBCDEAKGBJGHIAJGBKGHIACDBCDEAKGBJGA
    CDBCDEAKGACDBCDEAACDBCDNTRACDBCDEBJGACDBCDEBACDBCDOQRULACDBCDEAJGBKGACDBCDE
    AJGACDBCDEAACDBCDNQRACDBCDEBKGACDBCDEBACDBCDOTRULUJUHUH $.

  $( Adding the first row of a two-by-two determinant to its second row leaves
     the determinant unchanged: with rows ` A ` , ` B ` and ` C ` , ` D ` , the
     determinant ` ( ( A x. D ) - ( B x. C ) ) ` equals the one with rows
     ` A ` , ` B ` and ` ( A + C ) ` , ` ( B + D ) ` .  (Contributed by JAG,
     13-Oct-2026.) $)
  detaddsub $p |- ( ( ( A e. CC /\ B e. CC ) /\ ( C e. CC /\ D e. CC ) )
      -> ( ( A x. ( B + D ) ) - ( B x. ( A + C ) ) )
      = ( ( A x. D ) - ( B x. C ) ) ) $=
    ( cc wcel wa caddc co cmul cmin cc0 simpll adddid mulcl mulcld oveq1d eqtrd
    jca syl simplr simprr simprl oveq12d addsub4d mulcomd eqcomd subidd addlidd
    3eqtrd subcld ) AEFZBEFZGZCEFZDEFZGZGZABDHIJIZBACHIJIZKIZLADJIZBCJIZKIZHIZV
    DURVAABJIZVBHIZBAJIZVCHIZKIVFVHKIZVDHIVEURUSVGUTVIKURABDULUMUQMZULUMUQUAZUN
    UOUPUBZNURBACVLVKUNUOUPUCZNUDURVFVBVHVCURUNVFEFURULUMVKVLSABOTURADVKVMPZURU
    MULGVHEFURUMULVLVKSBAOTZURBCVLVNPZUEURVJLVDHURVJVHVHKILURVFVHVHKURVHVFURBAV
    LVKUFUGQURVHVPUHRQUJURVDURVBVCVOVQUKUIR $.

  $( Twice the signed area of a triangle given by coordinates is the same
     whether it is computed from the first vertex or from the second.  The
     vertices have coordinates ` A ` , ` B ` , then ` C ` , ` D ` , then
     ` E ` , ` F ` ; each side of the equation is a determinant of coordinate
     differences.  (Contributed by JAG, 13-Oct-2026.) $)
  det3cyc $p |- ( ( ( A e. CC /\ B e. CC /\ C e. CC )
      /\ ( D e. CC /\ E e. CC /\ F e. CC ) )
      -> ( ( ( C - A ) x. ( F - B ) ) - ( ( D - B ) x. ( E - A ) ) )
      = ( ( ( E - C ) x. ( B - D ) ) - ( ( F - D ) x. ( A - C ) ) ) ) $=
    ( cc wcel wa cmin co cmul cneg caddc subcld 3eqtrd eqcomd oveq12d eqtrd jca
    simpl3 simpl1 negcld simpr2 addcomd negsubd simpr1 simpl2 negsubdi2d addcld
    w3a nnncan2d mulcomd simpr3 wceq detaddsub syl mulneg1d mulcld neg2subd ) A
    GHZBGHZCGHZUKZDGHZEGHZFGHZUKZIZECJKZBDJKZLKZFDJKZACJKZLKZJKZCAJKZFBJKZLKZDB
    JKZEAJKZLKZJKZVIVPVTMZWALKZVQMZVRLKZJKZWBMZVSMZJKWCVIVPWDWFWANKZLKZWFWDVRNK
    ZLKZJKZWHVIVLWLVOWNJVIVLWKWDLKWLVIVJWKVKWDLVIWKVJVIWKWAWFNKWAVQJKVJVIWFWAVI
    VQVICAVAVBVCVHUAZVAVBVCVHUBZOZUCZVIEAVDVEVFVGUDZWQOZUEVIWAVQXAWRUFVIECAWTWP
    WQULPQVIWDVKVIDBVDVEVFVGUGZVAVBVCVHUHZUIQRVIWKWDVIWFWAWSXAUJVIVTVIDBXBXCOZU
    CZUMSVIVOWMWFLKWNVIVMWMVNWFLVIWMVMVIWMVRWDNKVRVTJKVMVIWDVRXEVIFBVDVEVFVGUNZ
    XCOZUEVIVRVTXGXDUFVIFDBXFXBXCULPQVIWFVNVICAWPWQUIQRVIWMWFVIWDVRXEXGUJWSUMSR
    VIWDGHZWFGHZIZVRGHZWAGHZIZIWOWHUOVIXJXMVIXHXIXEWSTVIXKXLXGXATTWDWFVRWAUPUQS
    VIWEWIWGWJJVIVTWAXDXAURVIVQVRWRXGURRVIWBVSVIVTWAXDXAUSVIVQVRWRXGUSUTPQ $.

  $( The signed area of a triangle with complex vertices ` A ` , ` B ` , ` C `
     does not depend on the vertex it is computed from: the imaginary part of
     ` ( ( * `` ( B - A ) ) x. ( C - A ) ) ` is invariant under the cyclic
     shift of the vertices.  The products themselves differ in general; only
     their imaginary parts agree.  (Contributed by JAG, 13-Oct-2026.) $)
  lawsinarea $p |- ( ( A e. CC /\ B e. CC /\ C e. CC )
      -> ( Im ` ( ( * ` ( B - A ) ) x. ( C - A ) ) )
      = ( Im ` ( ( * ` ( C - B ) ) x. ( A - B ) ) ) ) $=
    ( cc wcel w3a cmin co ccj cfv cmul cim cre simp2 simp1 subcld simp3 oveq12d
    resubd recnd wa wceq jca imcjmul syl imsubd eqtrd recld 3jca det3cyc eqcomd
    imcld ) ADEBDECDEFBAGHIJCAGHKHLJCBGHMJABGHLJKHCBGHLJABGHMJKHGHCBGHIJABGHKHL
    JADEBDECDEFBAGHIJCAGHKHLJCMJBMJGHALJBLJGHKHCLJBLJGHAMJBMJGHKHGHCBGHMJABGHLJ
    KHCBGHLJABGHMJKHGHADEBDECDEFBAGHIJCAGHKHLJBMJAMJGHCLJALJGHKHBLJALJGHCMJAMJG
    HKHGHCMJBMJGHALJBLJGHKHCLJBLJGHAMJBMJGHKHGHADEBDECDEFBAGHIJCAGHKHLJBAGHMJCA
    GHLJKHBAGHLJCAGHMJKHGHBMJAMJGHCLJALJGHKHBLJALJGHCMJAMJGHKHGHADEBDECDEFBAGHD
    ECAGHDEUABAGHIJCAGHKHLJBAGHMJCAGHLJKHBAGHLJCAGHMJKHGHUBADEBDECDEFBAGHDECAGH
    DEADEBDECDEFBAADEBDECDENADEBDECDEOPADEBDECDEFCAADEBDECDEQADEBDECDEOPUCBAGHC
    AGHUDUEADEBDECDEFBAGHMJCAGHLJKHBMJAMJGHCLJALJGHKHBAGHLJCAGHMJKHBLJALJGHCMJA
    MJGHKHGADEBDECDEFBAGHMJBMJAMJGHCAGHLJCLJALJGHKADEBDECDEFBAADEBDECDENADEBDEC
    DEOSADEBDECDEFCAADEBDECDEQADEBDECDEOUFRADEBDECDEFBAGHLJBLJALJGHCAGHMJCMJAMJ
    GHKADEBDECDEFBAADEBDECDENADEBDECDEOUFADEBDECDEFCAADEBDECDEQADEBDECDEOSRRUGA
    DEBDECDEFAMJDEALJDEBMJDEFBLJDECMJDECLJDEFUABMJAMJGHCLJALJGHKHBLJALJGHCMJAMJ
    GHKHGHCMJBMJGHALJBLJGHKHCLJBLJGHAMJBMJGHKHGHUBADEBDECDEFAMJDEALJDEBMJDEFBLJ
    DECMJDECLJDEFADEBDECDEFAMJDEALJDEBMJDEADEBDECDEFAMJADEBDECDEFAADEBDECDEOUHT
    ADEBDECDEFALJADEBDECDEFAADEBDECDEOULTADEBDECDEFBMJADEBDECDEFBADEBDECDENUHTU
    IADEBDECDEFBLJDECMJDECLJDEADEBDECDEFBLJADEBDECDEFBADEBDECDENULTADEBDECDEFCM
    JADEBDECDEFCADEBDECDEQUHTADEBDECDEFCLJADEBDECDEFCADEBDECDEQULTUIUCAMJALJBMJ
    BLJCMJCLJUJUEUGADEBDECDEFCBGHMJABGHLJKHCBGHLJABGHMJKHGHCMJBMJGHALJBLJGHKHCL
    JBLJGHAMJBMJGHKHGHADEBDECDEFCBGHMJABGHLJKHCMJBMJGHALJBLJGHKHCBGHLJABGHMJKHC
    LJBLJGHAMJBMJGHKHGADEBDECDEFCBGHMJCMJBMJGHABGHLJALJBLJGHKADEBDECDEFCBADEBDE
    CDEQADEBDECDENSADEBDECDEFABADEBDECDEOADEBDECDENUFRADEBDECDEFCBGHLJCLJBLJGHA
    BGHMJAMJBMJGHKADEBDECDEFCBADEBDECDEQADEBDECDENUFADEBDECDEFABADEBDECDEOADEBD
    ECDENSRRUKUGADEBDECDEFCBGHIJABGHKHLJCBGHMJABGHLJKHCBGHLJABGHMJKHGHADEBDECDE
    FCBGHDEABGHDEUACBGHIJABGHKHLJCBGHMJABGHLJKHCBGHLJABGHMJKHGHUBADEBDECDEFCBGH
    DEABGHDEADEBDECDEFCBADEBDECDEQADEBDECDENPADEBDECDEFABADEBDECDEOADEBDECDENPU
    CCBGHABGHUDUEUKUG $.

  ${
    cnrflinv.a $e |- ( ph -> A e. CC ) $.
    cnrflinv.w $e |- ( ph -> W e. CC ) $.
    cnrflinv.z $e |- ( ph -> Z e. CC ) $.
    cnrflinv.n $e |- ( ph -> W =/= A ) $.
    cnrflinv.e $e |- E = ( ( W - A ) / ( * ` ( W - A ) ) ) $.
    $( The reflection of the complex plane across the line through distinct
       points ` A ` and ` W ` maps ` Z ` to
       ` ( A + ( E x. ( * `` ( Z - A ) ) ) ) ` , where ` E ` is the number
       ` ( ( W - A ) / ( * `` ( W - A ) ) ) ` of absolute value ` 1 ` .  This
       theorem shows that the reflection is an involution: applying it twice
       returns ` Z ` .  (Contributed by JAG, 13-Oct-2026.) $)
    cnrflinv $p |- ( ph
        -> ( A + ( E x. ( * ` ( ( A + ( E x. ( * ` ( Z - A ) ) ) ) - A ) ) ) )
        = Z ) $=
      ( cmin co ccj cfv cmul caddc c1 cdiv oveq2d eqtrd wceq a1i subcld subne0d
      cc cjcld cjne0d divcld eqeltrd mulcld pncan2d fveq2d cjmuld cjcjd mulassd
      3eqtrd eqcomd cjdivd oveq12d divmuldivd mulcomd mulne0d mullidd pncan3d
      dividd oveq1d ) ABCBCEBKLZMNZOLZPLBKLZMNZOLZPLBVGPLEAVLVGBPAVLQVGOLZVGAVL
      CCMNZVGOLZOLZCVNOLZVGOLZVMAVKVOCOAVKVIMNVNVHMNZOLVOAVJVIMABVIFACVHACDBKLZ
      VTMNZRLZUECWBUAAJUBZAVTWAADBGFUCZAVTWDUFZAVTWDADBGFIUDZUGZUHUIZAVGAEBHFUC
      ZUFZUJUKULACVHWHWJUMAVSVGVNOAVGWIUNSUPSAVRVPACVNVGWHACWHUFWIUOUQAVQQVGOAV
      QVTWAOLZWKRLZQAVQWBWAVTRLZOLWKWAVTOLZRLWLACWBVNWMOWCAVNWBMNZWMACWBMWCULAW
      OWAWAMNZRLWMAVTWAWDWEWGURAWPVTWARAVTWDUNSTTUSAVTWAWAVTWDWEWEWDWGWFUTAWNWK
      WKRAWAVTWEWDVASUPAWKAVTWAWDWEUJAVTWAWDWEWFWGVBVETVFUPAVGWIVCTSABEFHVDT $.
  $}

  ${
    cnrflfix.a $e |- ( ph -> A e. CC ) $.
    cnrflfix.w $e |- ( ph -> W e. CC ) $.
    cnrflfix.n $e |- ( ph -> W =/= A ) $.
    cnrflfix.e $e |- E = ( ( W - A ) / ( * ` ( W - A ) ) ) $.
    $( The reflection across the line through distinct points ` A ` and ` W `
       (see ~ cnrflinv ) fixes both ` A ` and ` W ` .  (Contributed by JAG,
       13-Oct-2026.) $)
    cnrflfix $p |- ( ph
        -> ( ( A + ( E x. ( * ` ( A - A ) ) ) ) = A
        /\ ( A + ( E x. ( * ` ( W - A ) ) ) ) = W ) ) $=
      ( cmin co ccj cfv cmul caddc wceq cc0 subidd a1i eqtrd oveq2d fveq2d cdiv
      cj0 cc subcld cjcld subne0d cjne0d divcld eqeltrd mul01d addridd divcan1d
      oveq1d pncan3d jca ) ABCBBIJZKLZMJZNJZBOBCDBIJZKLZMJZNJZDOAUTBPNJBAUSPBNA
      USCPMJPAURPCMAURPKLZPAUQPKABEQUAVEPOAUCRSTACACVAVBUBJZUDCVFOAHRZAVAVBADBF
      EUEZAVAVHUFZAVAVHADBFEGUGUHZUIUJUKSTABEULSAVDBVANJDAVCVABNAVCVFVBMJVAACVF
      VBMVGUNAVAVBVHVIVJUMSTABDEFUOSUP $.
  $}

  ${
    cnrflsw.a $e |- ( ph -> A e. CC ) $.
    cnrflsw.b $e |- ( ph -> B e. CC ) $.
    cnrflsw.z $e |- ( ph -> Z e. CC ) $.
    cnrflsw.n $e |- ( ph -> B =/= A ) $.
    cnrflsw.d $e |- D = ( ( B - A ) / ( * ` ( B - A ) ) ) $.
    cnrflsw.e $e |- E = ( ( A - B ) / ( * ` ( A - B ) ) ) $.
    $( The reflection across the line through distinct points ` A ` and ` B `
       (see ~ cnrflinv ) takes the same value at every point ` Z ` whether it
       is written from ` A ` or from ` B ` .  (Contributed by JAG,
       13-Oct-2026.) $)
    cnrflsw $p |- ( ph -> ( B + ( E x. ( * ` ( Z - B ) ) ) )
        = ( A + ( D x. ( * ` ( Z - A ) ) ) ) ) $=
      ( cmin co ccj cfv cmul caddc eqcomd eqtrd cdiv cneg a1i negsubdi2d fveq2d
      subcld cjnegd oveq12d cjcld subne0d cjne0d div2negd 3eqtrd oveq1d npncand
      wceq oveq2d cjaddd cc divcld eqeltrd adddid mulcld addassd add32d pncan3d
      divcan1d ) ACEFCMNZOPZQNZRNCDVIQNZRNZBDFBMNZOPZQNZRNZAVJVKCRAEDVIQAECBMNZ
      VQOPZUANZDAEBCMNZVTOPZUANZVQUBZVRUBZUANVSEWBUPALUCAVTWCWAWDUAAWCVTACBHGUD
      SZAWAWCOPWDAVTWCOWEUEAVQACBHGUFZUGTUHAVQVRWFAVQWFUIZAVQWFACBHGJUJUKZULUMA
      DVSDVSUPAKUCZSTUNUQAVPVLAVPBVQRNZVKRNZVLAVPBVKVQRNZRNZBVKRNVQRNZWKAVOWLBR
      AVODVIVRRNZQNVKDVRQNZRNWLAVNWODQAVNVHVQRNZOPWOAVMWQOAWQVMAFCBIHGUOSUEAVHV
      QAFCIHUFZWFURTUQADVIVRADVSUSWIAVQVRWFWGWHUTVAZAVHWRUIZWGVBAWPVQVKRAWPVSVR
      QNVQADVSVRQWIUNAVQVRWFWGWHVGTUQUMUQAWNWMABVKVQGADVIWSWTVCZWFVDSABVKVQGXAW
      FVEUMAWJCVKRABCGHVFUNTST $.
  $}

  ${
    $d A x y $.  $d B x y $.
    ang2exp.1 $e |- F
        = ( x e. ( CC \ { 0 } ) , y e. ( CC \ { 0 } )
        |-> ( Im ` ( log ` ( y / x ) ) ) ) $.
    ang2exp.a $e |- ( ph -> A e. CC ) $.
    ang2exp.an $e |- ( ph -> A =/= 0 ) $.
    ang2exp.b $e |- ( ph -> B e. CC ) $.
    ang2exp.bn $e |- ( ph -> B =/= 0 ) $.
    $( The rotation by twice the signed angle from a nonzero complex number
       ` A ` to a nonzero ` B ` has coefficient
       ` ( ( B / A ) / ( * `` ( B / A ) ) ) ` , a rational expression in ` A `
       and ` B ` .  Here ` F ` is the signed angle function, which maps nonzero
       ` x ` and ` y ` to ` ( Im `` ( log `` ( y / x ) ) ) ` , so that
       ` ( A F B ) ` is the angle from ` A ` to ` B ` .  (Contributed by JAG,
       13-Oct-2026.) $)
    ang2exp $p |- ( ph -> ( exp ` ( _i x. ( 2 x. ( A F B ) ) ) )
        = ( ( B / A ) / ( * ` ( B / A ) ) ) ) $=
      ( ci c2 co cmul ce cfv cdiv cexp wcel ccj cabs clog angvald oveq2d fveq2d
      cim cc ax-icn a1i divcld divne0d logcld imcld recnd mul12d cz wceq mulcld
      2cn 2z efexp syl2anc 3eqtrd cc0 wne efiarg oveq1d abscld sqdivd absvalsqd
      absne0d sqvald cjcld cjne0d divcan5d eqtrd ) ALMDEFNZONZONZPQZEDRNZWBONZW
      BWBUAQZONZRNZWBWDRNAWAWBMSNZWBUBQZMSNZRNZWCWIRNWFAWALWBUCQZUGQZONZPQZMSNZ
      WBWHRNZMSNWJAWALMWLONZONZPQMWMONZPQZWOAVTWRPAVSWQLOAVRWLMOABCFDEGHIJKUDUE
      UEUFAWRWSPALMWLLUHTAUIUJZMUHTAUTUJAWLAWKAWBAEDJHIUKZAEDJHKIULZUMUNUOZUPUF
      AWMUHTMUQTZWTWOURALWLXAXDUSXEAVAUJWMMVBVCVDAWNWPMSAWBUHTWBVEVFWNWPURXBXCW
      BVGVCVHAWBWHXBAWHAWBXBVIUOAWBXBXCVLVJVDAWGWCWIRAWBXBVMVHAWIWEWCRAWBXBVKUE
      VDAWBWDWBXBAWBXBVNXBAWBXBXCVOXCVPVQ $.
  $}

  ${
    $d A x y $.  $d B x y $.  $d C x y $.
    cnrfl2.1 $e |- F
        = ( x e. ( CC \ { 0 } ) , y e. ( CC \ { 0 } )
        |-> ( Im ` ( log ` ( y / x ) ) ) ) $.
    cnrfl2.a $e |- ( ph -> A e. CC ) $.
    cnrfl2.b $e |- ( ph -> B e. CC ) $.
    cnrfl2.c $e |- ( ph -> C e. CC ) $.
    cnrfl2.z $e |- ( ph -> Z e. CC ) $.
    cnrfl2.bn $e |- ( ph -> B =/= A ) $.
    cnrfl2.cn $e |- ( ph -> C =/= A ) $.
    cnrfl2.d $e |- D = ( ( B - A ) / ( * ` ( B - A ) ) ) $.
    cnrfl2.e $e |- E = ( ( C - A ) / ( * ` ( C - A ) ) ) $.
    $( The reflection across the line through ` A ` and ` B ` followed by the
       reflection across the line through ` A ` and ` C ` is the rotation about
       ` A ` by twice the signed angle from ` ( B - A ) ` to ` ( C - A ) ` .
       ` F ` is the signed angle function, as in ~ ang2exp .  (Contributed by
       JAG, 13-Oct-2026.) $)
    cnrfl2 $p |- ( ph
        -> ( A + ( E x. ( * ` ( ( A + ( D x. ( * ` ( Z - A ) ) ) ) - A ) ) ) )
        = ( A
        + ( ( exp ` ( _i x. ( 2 x. ( ( B - A ) F ( C - A ) ) ) ) )
        x. ( Z - A ) ) ) ) $=
      ( co cmin ccj cfv cmul caddc ci c2 ce cdiv wceq a1i subcld subne0d cjne0d
      cc cjcld divcld eqeltrd mulcld pncan2d fveq2d cjmuld cjcjd oveq2d mulassd
      3eqtrd eqcomd cjdivd oveq12d divmuldivd mulcomd ang2exp divdivdivd oveq1d
      eqtrd ) AHDGJDUATZUBUCZUDTZUETDUATZUBUCZUDTZUFUGEDUATZFDUATZITUDTUDTUHUCZ
      VPUDTZDUEAWAHGUBUCZUDTZVPUDTZWEAWAHWFVPUDTZUDTZWHAVTWIHUDAVTVRUBUCWFVQUBU
      CZUDTWIAVSVRUBADVRLAGVQAGWBWBUBUCZUITZUOGWMUJARUKZAWBWLAEDMLULZAWBWOUPZAW
      BWOAEDMLPUMZUNZUQURZAVPAJDOLULZUPZUSUTVAAGVQWSXAVBAWKVPWFUDAVPWTVCVDVFVDA
      WHWJAHWFVPAHWCWCUBUCZUITZUOHXCUJASUKZAWCXBAFDNLULZAWCXEUPZAWCXEAFDNLQUMZU
      NZUQURAGWSUPWTVEVGVOAWGWDVPUDAWGWCWLUDTZWBXBUDTZUITZWDAWGXCWLWBUITZUDTXIX
      BWBUDTZUITXKAHXCWFXLUDXDAWFWMUBUCWLWLUBUCZUITXLAGWMUBWNVAAWBWLWOWPWRVHAXN
      WBWLUIAWBWOVCVDVFVIAWCXBWLWBXEXFWPWOXHWQVJAXMXJXIUIAXBWBXFWOVKVDVFAWDXKAW
      DWCWBUITZXOUBUCZUITXOXBWLUITZUITXKABCWBWCIKWOWQXEXGVLAXPXQXOUIAWCWBXEWOWQ
      VHVDAWCWBXBWLXEWOXFWPWQWRXHVMVFVGVOVNVOVD $.
  $}

  ${
    $d A x y $.  $d B x y $.
    angioo.1 $e |- F
        = ( x e. ( CC \ { 0 } ) , y e. ( CC \ { 0 } )
        |-> ( Im ` ( log ` ( y / x ) ) ) ) $.
    angioo.a $e |- ( ph -> A e. CC ) $.
    angioo.an $e |- ( ph -> A =/= 0 ) $.
    angioo.b $e |- ( ph -> B e. CC ) $.
    angioo.bn $e |- ( ph -> B =/= 0 ) $.
    $( The signed angle from a nonzero complex number ` A ` to a nonzero ` B `
       lies in the open interval ` ( 0 (,) _pi ) ` exactly when the imaginary
       part of ` ( B / A ) ` is positive. ` F ` is the signed angle function,
       as in ~ ang2exp .  (Contributed by JAG, 13-Oct-2026.) $)
    angioo $p |- ( ph
        -> ( ( A F B ) e. ( 0 (,) _pi ) <-> 0 < ( Im ` ( B / A ) ) ) ) $=
      ( co cc0 wcel cdiv cfv cim clt wbr adantr cpi cioo clog angvald eleq1d wa
      cabs csin simpr sinq12gt0 syl cc wne divcld divne0d sinarg syl2anc abscld
      wceq cr absne0d imdivd eqtrd breqtrd wb crp absrpcl rpgt0d gt0div syl3anc
      imcld mpbird ex wi argimgt0 impbid bitrd ) ADEFLZMUAUBLZNEDOLZUCPQPZVSNZM
      VTQPZRSZAVRWAVSABCFDEGHIJKUDUEAWBWDAWBWDAWBUFZWDMWCVTUGPZOLZRSZWEMWAUHPZW
      GRWEWBMWIRSAWBUIWAUJUKWEWIVTWFOLQPZWGWEVTULNZVTMUMZWIWJUSAWKWBAEDJHIUNZTZ
      AWLWBAEDJHKIUOZTVTUPUQWEWFVTAWFUTNZWBAVTWMURTZWNAWFMUMWBAVTWMWOVATVBVCVDW
      EWCUTNZWPMWFRSZWDWHVEAWRWBAVTWMVKTWQAWSWBAWFAWKWLWFVFNWMWOVTVGUQVHTWCWFVI
      VJVLVMAWKWDWBVNWMWKWDWBVTVOVMUKVPVQ $.
  $}

  ${
    $d A x y $.  $d B x y $.  $d C x y $.
    ang180pos.1 $e |- F
        = ( x e. ( CC \ { 0 } ) , y e. ( CC \ { 0 } )
        |-> ( Im ` ( log ` ( y / x ) ) ) ) $.
    ang180pos.a $e |- ( ph -> A e. CC ) $.
    ang180pos.b $e |- ( ph -> B e. CC ) $.
    ang180pos.c $e |- ( ph -> C e. CC ) $.
    ang180pos.ab $e |- ( ph -> A =/= B ) $.
    ang180pos.bc $e |- ( ph -> B =/= C ) $.
    ang180pos.ca $e |- ( ph -> C =/= A ) $.
    ang180pos.o $e |- ( ph -> ( ( B - A ) F ( C - A ) ) e. ( 0 (,) _pi ) ) $.
    $( If the angle at ` A ` of the triangle with vertices ` A ` , ` B ` ,
       ` C ` , measured from ` ( B - A ) ` to ` ( C - A ) ` , lies in
       ` ( 0 (,) _pi ) ` , so that the triangle is positively oriented, then so
       do its angles at ` B ` and at ` C ` taken in the same cyclic order, and
       the three angles sum to ` _pi ` . ` F ` is the signed angle function, as
       in ~ ang2exp .  (Contributed by JAG, 13-Oct-2026.) $)
    ang180pos $p |- ( ph
        -> ( ( ( C - B ) F ( A - B ) ) e. ( 0 (,) _pi )
        /\ ( ( A - C ) F ( B - C ) ) e. ( 0 (,) _pi )
        /\ ( ( ( ( C - B ) F ( A - B ) ) + ( ( A - C ) F ( B - C ) ) )
        + ( ( B - A ) F ( C - A ) ) ) = _pi ) ) $=
      ( co cc0 wcel clt wbr cmin cpi cioo caddc wceq cdiv cim cfv ccj cmul cabs
      c2 cexp subcld necomd subne0d angioo mpbid cc wne jca imdivcjabs2 syl2anc
      wa breqtrd cr wb cjcld mulcld imcld abscld resqcld absne0d sqgt0d syl3anc
      gt0div mpbird lawsinarea breqtrrd cneg wo cpr w3a 3jca ang180 elpri wn wi
      syl pire renegcl ax-mp a1i 0re elioore readdcld pipos lt0neg2 mpbi simpld
      eliooord addgt0d lttrd ltned neneqd orel1 mpd ) AFEUAPZDEUAPZGPZQUBUCPZRZ
      DFUAPZEFUAPZGPZXKRZXJXOUDPZEDUAPZFDUAPZGPZUDPZUBUEZAXLQXIXHUFPUGUHZSTAQXH
      UIUHZXIUJPZUGUHZXHUKUHZULUMPZUFPZYCSAQYFSTZQYISTZAQXRUIUHZXSUJPZUGUHZYFSA
      QYNSTZQYNXRUKUHZULUMPZUFPZSTZAQXSXRUFPUGUHZYRSAXTXKRZQYTSTOABCXRXSGHAEDJI
      UNZAEDJIADELUOUPZAFDKIUNZAFDKINUPUQURAXRUSRZXRQUTZVDXSUSRYTYRUEAUUEUUFUUB
      UUCVAUUDXRXSVBVCVEAYNVFRYQVFRQYQSTYOYSVGAYMAYLXSAXRUUBVHUUDVIVJAYPAXRUUBV
      KZVLAYPUUGAXRUUBUUCVMVNYNYQVPVOVQADUSRZEUSRZFUSRZYNYFUEIJKDEFVRVOVEZAYFVF
      RYHVFRQYHSTYJYKVGAYEAYDXIAXHAFEKJUNZVHADEIJUNZVIVJAYGAXHUULVKZVLAYGUUNAXH
      UULAFEKJAEFMUOUPZVMVNYFYHVPVOURAXHUSRZXHQUTZVDXIUSRYCYIUEAUUPUUQUULUUOVAU
      UMXHXIVBVCVSABCXHXIGHUULUUOUUMADEIJLUPUQVQZAXPQXNXMUFPUGUHZSTAQXMUIUHZXNU
      JPZUGUHZXMUKUHZULUMPZUFPZUUSSAQUVBSTZQUVESTZAQYFUVBSUUKAUUIUUJUUHYFUVBUEJ
      KIEFDVRVOVEAUVBVFRUVDVFRQUVDSTUVFUVGVGAUVAAUUTXNAXMADFIKUNZVHAEFJKUNZVIVJ
      AUVCAXMUVHVKZVLAUVCUVJAXMUVHADFIKAFDNUOZUPZVMVNUVBUVDVPVOURAXMUSRZXMQUTZV
      DXNUSRUUSUVEUEAUVMUVNUVHUVLVAUVIXMXNVBVCVSABCXMXNGHUVHUVLUVIAEFJKMUPUQVQZ
      AYAUBVTZUEZYBWAZYBAYAUVPUBWBRZUVRAUUHUUIUUJWCDEUTZEFUTZDFUTZWCUVSAUUHUUIU
      UJIJKWDAUVTUWAUWBLMUVKWDBCDEFGHWEVCYAUVPUBWFWIAUVQWGUVRYBWHAYAUVPAUVPYAAU
      VPYAUVPVFRZAUBVFRZUWCWJUBWKWLWMZAUVPQYAUWEQVFRAWNWMAXQXTAXJXOAXLXJVFRUURX
      JQUBWOWIZAXPXOVFRUVOXOQUBWOWIZWPZAUUAXTVFROXTQUBWOWIZWPUVPQSTZAQUBSTZUWJW
      QUWDUWKUWJVGWJUBWRWLWSWMAXQXTUWHUWIAXJXOUWFUWGAQXJSTZXJUBSTZAXLUWLUWMVDUU
      RXJQUBXAWIWTAQXOSTZXOUBSTZAXPUWNUWOVDUVOXOQUBXAWIWTXBAQXTSTZXTUBSTZAUUAUW
      PUWQVDOXTQUBXAWIWTXBXCXDUOXEUVQYBXFWIXGWD $.
  $}

  ${
    $d A x y $.  $d B x y $.  $d R x y $.
    morlemfix.f $e |- F
        = ( x e. ( CC \ { 0 } ) , y e. ( CC \ { 0 } )
        |-> ( Im ` ( log ` ( y / x ) ) ) ) $.
    morlemfix.a $e |- ( ph -> A e. CC ) $.
    morlemfix.b $e |- ( ph -> B e. CC ) $.
    morlemfix.r $e |- ( ph -> R e. CC ) $.
    morlemfix.ba $e |- ( ph -> B =/= A ) $.
    morlemfix.ra $e |- ( ph -> R =/= A ) $.
    morlemfix.rb $e |- ( ph -> R =/= B ) $.
    morlemfix.1 $e |- ( ph -> ( ( B - A ) F ( R - A ) ) = X ) $.
    morlemfix.2 $e |- ( ph -> ( ( R - B ) F ( A - B ) ) = Y ) $.
    $( Let ` X ` be the signed angle at ` A ` from ` ( B - A ) ` to
       ` ( R - A ) ` , and ` Y ` the signed angle at ` B ` from ` ( R - B ) `
       to ` ( A - B ) ` .  Then the rotation about ` B ` by ` ( 2 x. Y ) `
       followed by the rotation about ` A ` by ` ( 2 x. X ) ` fixes ` R ` :
       each rotation is the composite of two reflections ( ~ cnrfl2 ), and the
       reflections across the line through ` A ` and ` B ` cancel.
       (Contributed by JAG, 13-Oct-2026.) $)
    morlemfix $p |- ( ph
        -> ( A
        + ( ( exp ` ( _i x. ( 2 x. X ) ) )
        x. ( ( B + ( ( exp ` ( _i x. ( 2 x. Y ) ) ) x. ( R - B ) ) ) - A ) ) )
        = R ) $=
      ( cmul co ci c2 ce cfv cmin caddc ccj cdiv oveq2d fveq2d wceq eqid simprd
      cnrflfix oveq1d eqcomd necomd cnrfl2 oveq12d subcld subne0d cjne0d divcld
      eqtrd cjcld mulcld addcld cnrflsw cnrflinv ) ADUAUBHSTZSTZUCUDZEUAUBISTZS
      TZUCUDZFEUETZSTZUFTZDUETZSTZUFTZDUAUBEDUETZFDUETZGTZSTZSTZUCUDZEDEUETZWHU
      GUDZUHTZVPUGUDZSTZUFTZDUETZSTZUFTZFAWPWAAWOVTDUFAWGVLWNVSSAWFVKUCAWEVJUAS
      AWDHUBSQUIUIUJAWMVRDUEAWMEUAUBVPWHGTZSTZSTZUCUDZVPSTZUFTZVRAWMEWJEVPWKUHT
      ZWKSTUFTZEUETZUGUDZSTZUFTZXBAXHWMAXGWLEUFAXFWKWJSAXEVPUGAXDFEUEAEXCEEUETU
      GUDSTUFTEUKXDFUKAEXCFLMPXCULZUNUMUOUJUIUIUPABCEFDXCWJGFJLMKMPAEDNUQZXIWJU
      LZURVDAXAVQEUFAWTVOVPSAWSVNUCAWRVMUASAWQIUBSRUIUIUJUOUIVDUOUSUIUPAWPDWCWC
      UGUDZUHTZDWBWBUGUDUHTZWNUGUDZSTZUFTZDUETZUGUDZSTZUFTZFAYAWPABCDEFXNXMGWMJ
      KLMAEWLLAWJWKAWHWIADEKLUTZAWHYBVEAWHYBADEKLXJVAVBVCAVPAFEMLUTVEVFVGNOXNUL
      ZXMULZURUPAYADXMXLSTZUFTZFAXTYEDUFAXSXLXMSAXRWCUGAXQFDUEAXQDXNDXNXLSTUFTZ
      DUETZUGUDZSTZUFTFAXPYJDUFAXOYIXNSAWNYHUGAWMYGDUEADEXNWJFKLMNYCXKVHUOUJUIU
      IADXNEFKLMNYCVIVDUOUJUIUIADXMDDUETUGUDSTUFTDUKYFFUKADXMFKMOYDUNUMVDVDVD
      $.
  $}

  ${
    $d A x y $.  $d B x y $.  $d C x y $.  $d P x y $.  $d Q x y $.
    $d R x y $.
    morlemfix3.f $e |- F
        = ( x e. ( CC \ { 0 } ) , y e. ( CC \ { 0 } )
        |-> ( Im ` ( log ` ( y / x ) ) ) ) $.
    morlemfix3.a $e |- ( ph -> A e. CC ) $.
    morlemfix3.b $e |- ( ph -> B e. CC ) $.
    morlemfix3.c $e |- ( ph -> C e. CC ) $.
    morlemfix3.p $e |- ( ph -> P e. CC ) $.
    morlemfix3.q $e |- ( ph -> Q e. CC ) $.
    morlemfix3.r $e |- ( ph -> R e. CC ) $.
    morlemfix3.ab $e |- ( ph -> A =/= B ) $.
    morlemfix3.bc $e |- ( ph -> B =/= C ) $.
    morlemfix3.ca $e |- ( ph -> C =/= A ) $.
    morlemfix3.ra $e |- ( ph -> R =/= A ) $.
    morlemfix3.rb $e |- ( ph -> R =/= B ) $.
    morlemfix3.pb $e |- ( ph -> P =/= B ) $.
    morlemfix3.pc $e |- ( ph -> P =/= C ) $.
    morlemfix3.qc $e |- ( ph -> Q =/= C ) $.
    morlemfix3.qa $e |- ( ph -> Q =/= A ) $.
    morlemfix3.1 $e |- ( ph -> ( ( B - A ) F ( R - A ) ) = X ) $.
    morlemfix3.2 $e |- ( ph -> ( ( Q - A ) F ( C - A ) ) = X ) $.
    morlemfix3.3 $e |- ( ph -> ( ( C - B ) F ( P - B ) ) = Y ) $.
    morlemfix3.4 $e |- ( ph -> ( ( R - B ) F ( A - B ) ) = Y ) $.
    morlemfix3.5 $e |- ( ph -> ( ( A - C ) F ( Q - C ) ) = Z ) $.
    morlemfix3.6 $e |- ( ph -> ( ( P - C ) F ( B - C ) ) = Z ) $.
    $( The fixed-point equations of ~ morlemfix at all three sides of the
       triangle with vertices ` A ` , ` B ` , ` C ` .  The lines from ` A ` to
       ` R ` and to ` Q ` make the equal angles ` X ` with the sides at ` A ` ;
       likewise ` Y ` at ` B ` for ` P ` and ` R ` , and ` Z ` at ` C ` for
       ` Q ` and ` P ` .  The rotations about consecutive vertices by twice
       these angles compose to maps fixing ` R ` , ` P ` and ` Q `
       respectively.  (Contributed by JAG, 13-Oct-2026.) $)
    morlemfix3 $p |- ( ph
        -> ( ( A
        + ( ( exp ` ( _i x. ( 2 x. X ) ) )
        x. ( ( B + ( ( exp ` ( _i x. ( 2 x. Y ) ) ) x. ( R - B ) ) ) - A ) ) )
        = R
        /\ ( B
        + ( ( exp ` ( _i x. ( 2 x. Y ) ) )
        x. ( ( C + ( ( exp ` ( _i x. ( 2 x. Z ) ) ) x. ( P - C ) ) ) - B ) ) )
        = P
        /\ ( C
        + ( ( exp ` ( _i x. ( 2 x. Z ) ) )
        x. ( ( A + ( ( exp ` ( _i x. ( 2 x. X ) ) ) x. ( Q - A ) ) ) - C ) ) )
        = Q ) ) $=
      ( ci c2 cmul co ce cfv cmin caddc wceq necomd morlemfix 3jca ) ADUPUQKURU
      SURUSUTVAZEUPUQLURUSURUSUTVAZIEVBUSURUSVCUSDVBUSURUSVCUSIVDEVIFUPUQMURUSU
      RUSUTVAZGFVBUSURUSVCUSEVBUSURUSVCUSGVDFVJDVHHDVBUSURUSVCUSFVBUSURUSVCUSHV
      DABCDEIJKLNOPTADEUAVEUDUEUJUMVFABCEFGJLMNPQRAEFUBVEUFUGULUOVFABCFDHJMKNQO
      SAFDUCVEUHUIUNUKVFVG $.
  $}

  ${
    $d A x y $.  $d B x y $.
    morlemcub.f $e |- F
        = ( x e. ( CC \ { 0 } ) , y e. ( CC \ { 0 } )
        |-> ( Im ` ( log ` ( y / x ) ) ) ) $.
    morlemcub.a $e |- ( ph -> A e. CC ) $.
    morlemcub.an $e |- ( ph -> A =/= 0 ) $.
    morlemcub.b $e |- ( ph -> B e. CC ) $.
    morlemcub.bn $e |- ( ph -> B =/= 0 ) $.
    morlemcub.x $e |- X = ( ( A F B ) / 3 ) $.
    $( If ` X ` is one third of the signed angle ` ( A F B ) ` , the cube of
       the rotation coefficient ` ( exp `` ( _i x. ( 2 x. X ) ) ) ` is the
       rotation coefficient for twice the whole angle. ` F ` is the signed
       angle function, as in ~ ang2exp .  (Contributed by JAG, 13-Oct-2026.) $)
    morlemcub $p |- ( ph -> ( ( exp ` ( _i x. ( 2 x. X ) ) ) ^ 3 )
        = ( exp ` ( _i x. ( 2 x. ( A F B ) ) ) ) ) $=
      ( ci c2 cmul co c3 cc a1i cfv cexp wcel wceq ax-icn 2cn cdiv clog angvald
      ce cz cim divcld divne0d logcld imcld recnd eqeltrd 3cn cc0 wne mulcld 3z
      3ne0 efexp syl2anc eqcomd mul12d oveq2d divcan2d eqtrd fveq2d ) ANOGPQZPQ
      ZUJUARUBQZRVNPQZUJUAZNODEFQZPQZPQZUJUAAVQVOAVNSUCRUKUCZVQVOUDANVMNSUCAUET
      ZAOGOSUCAUFTZAGVRRUGQZSGWDUDAMTZAVRRAVREDUGQZUHUAZULUAZSABCFDEHIJKLUIAWHA
      WGAWFAEDKIJUMAEDKILJUNUOUPUQURZRSUCAUSTZRUTVAAVDTZUMURZVBZVBWAAVCTVNRVEVF
      VGAVPVTUJAVPNRVMPQZPQVTARNVMWJWBWMVHAWNVSNPAWNORGPQZPQVSAROGWJWCWLVHAWOVR
      OPAWORWDPQVRAGWDRPWEVIAVRRWIWJWKVJVKVIVKVIVKVLVK $.
  $}

  ${
    $d A x y $.  $d B x y $.  $d C x y $.
    morlemid.f $e |- F
        = ( x e. ( CC \ { 0 } ) , y e. ( CC \ { 0 } )
        |-> ( Im ` ( log ` ( y / x ) ) ) ) $.
    morlemid.x $e |- X = ( ( ( B - A ) F ( C - A ) ) / 3 ) $.
    morlemid.y $e |- Y = ( ( ( C - B ) F ( A - B ) ) / 3 ) $.
    morlemid.z $e |- Z = ( ( ( A - C ) F ( B - C ) ) / 3 ) $.
    morlemid.a $e |- ( ph -> A e. CC ) $.
    morlemid.b $e |- ( ph -> B e. CC ) $.
    morlemid.c $e |- ( ph -> C e. CC ) $.
    morlemid.w $e |- ( ph -> W e. CC ) $.
    morlemid.ab $e |- ( ph -> A =/= B ) $.
    morlemid.bc $e |- ( ph -> B =/= C ) $.
    morlemid.ca $e |- ( ph -> C =/= A ) $.
    $( Let ` X ` , ` Y ` , ` Z ` be one third of the angles of the triangle
       with vertices ` A ` , ` B ` , ` C ` .  The rotations about ` C ` , ` B `
       and ` A ` by six times these angles, applied in that order, compose to
       the identity: by ~ cnrfl2 each is the composite of two reflections in
       sides of the triangle, and the reflections cancel in pairs.
       (Contributed by JAG, 13-Oct-2026.) $)
    morlemid $p |- ( ph
        -> ( A
        + ( ( ( exp ` ( _i x. ( 2 x. X ) ) ) ^ 3 )
        x. ( ( B
        + ( ( ( exp ` ( _i x. ( 2 x. Y ) ) ) ^ 3 )
        x. ( ( C + ( ( ( exp ` ( _i x. ( 2 x. Z ) ) ) ^ 3 ) x. ( W - C ) ) )
        - B ) ) ) - A ) ) ) = W ) $=
      ( ci c2 cmul co ce cfv c3 cexp cmin caddc subcld necomd subne0d morlemcub
      oveq1d oveq2d oveq12d ccj cdiv cc cjcld cjne0d divcld mulcld eqid cnrflsw
      addcld cnrfl2 eqtrd eqcomd fveq2d cnrflinv eqeltrrd ) ADUCUDIUEUFUEUFUGUH
      UIUJUFZEUCUDJUEUFUEUFUGUHUIUJUFZFUCUDKUEUFUEUFUGUHUIUJUFZHFUKUFZUEUFZULUF
      ZEUKUFZUEUFZULUFZDUKUFZUEUFZULUFDUCUDEDUKUFZFDUKUFZGUFUEUFUEUFUGUHZEUCUDF
      EUKUFZDEUKUFZGUFUEUFUEUFUGUHZFUCUDDFUKUFZEFUKUFZGUFUEUFUEUFUGUHZVSUEUFZUL
      UFZEUKUFZUEUFZULUFZDUKUFZUEUFZULUFZHAWFXBDULAVPWIWEXAUEABCWGWHGILAEDQPUMA
      EDQPADETUNZUOAFDRPUMAFDRPUBUOMUPAWDWTDUKAWCWSEULAVQWLWBWRUEABCWJWKGJLAFER
      QUMAFERQAEFUAUNZUOADEPQUMZADEPQTUOZNUPAWAWQEUKAVTWPFULAVRWOVSUEABCWMWNGKL
      ADFPRUMZADFPRAFDUBUNZUOZAEFQRUMZAEFQRUAUOZOUPUQURUQUSURUQUSURAXCDWHWHUTUH
      VAUFZDWGWGUTUHVAUFZXAUTUHZUEUFZULUFZDUKUFZUTUHZUEUFZULUFZHAYAXCABCDEFXNXM
      GWTLPQRAEWKWKUTUHZVAUFZFWMWMUTUHZVAUFZVSUTUHZUEUFZULUFZEUKUFZUTUHZUEUFZUL
      UFZWTVBAYLEYCEWJWJUTUHVAUFZWRUTUHZUEUFZULUFZEUKUFZUTUHZUEUFZULUFZWTAYTYLA
      YSYKEULAYRYJYCUEAYQYIUTAYPYHEUKAYPEYMEYMYJUEUFULUFZEUKUFZUTUHZUEUFZULUFYH
      AYOUUDEULAYNUUCYMUEAWRUUBUTAWQUUAEUKAUUAWQAUUAFWNWNUTUHZVAUFZYHFUKUFZUTUH
      ZUEUFZULUFZWQAFEUUFYMYHRQAFYGRAYEYFAWMYDXHAWMXHVCAWMXHXJVDVEAVSAHFSRUMVCV
      FVIZUAUUFVGZYMVGZVHABCFDEYEUUFGHLRPQSXIUAYEVGZUULVJZVKVLUQVMURURAEYMFYHQR
      UUKXEUUMVNVKUQVMURURVLABCEFDYMYCGWQLQRPAUUJWQVBUUOAFUUIRAUUFUUHAWNUUEXKAW
      NXKVCAWNXKXLVDVEAUUGAYHFUUKRUMVCVFVIVOXETUUMYCVGZVJVKZAEYKQAYCYJAWKYBXFAW
      KXFVCAWKXFXGVDVEAYIAYHEUUKQUMVCVFVIVOXDUBXNVGZXMVGZVJVLAYADXMYHDUKUFZUTUH
      ZUEUFZULUFZHAXTUVBDULAXSUVAXMUEAXRUUTUTAXQYHDUKAXQDXNDXNUVAUEUFULUFZDUKUF
      ZUTUHZUEUFZULUFZYHAUVHXQAUVGXPDULAUVFXOXNUEAUVEXAUTAUVDWTDUKAUVDYLWTAYLUV
      DADEXNYCYHPQUUKXDUURUUPVHVLUUQVKUQVMURURVLADXNEYHPQUUKXDUURVNVKUQVMURURAU
      VCDXMDXMHDUKUFUTUHUEUFULUFZDUKUFZUTUHZUEUFZULUFHAUVBUVLDULAUVAUVKXMUEAUUT
      UVJUTAYHUVIDUKADFXMYEHPRSUBUUSUUNVHUQVMURURADXMFHPRSUBUUSVNVKVKVKVK $.
  $}

  ${
    $d A x y $.  $d B x y $.  $d C x y $.
    morlemj.f $e |- F
        = ( x e. ( CC \ { 0 } ) , y e. ( CC \ { 0 } )
        |-> ( Im ` ( log ` ( y / x ) ) ) ) $.
    morlemj.x $e |- X = ( ( ( B - A ) F ( C - A ) ) / 3 ) $.
    morlemj.y $e |- Y = ( ( ( C - B ) F ( A - B ) ) / 3 ) $.
    morlemj.z $e |- Z = ( ( ( A - C ) F ( B - C ) ) / 3 ) $.
    morlemj.a $e |- ( ph -> A e. CC ) $.
    morlemj.b $e |- ( ph -> B e. CC ) $.
    morlemj.c $e |- ( ph -> C e. CC ) $.
    morlemj.ab $e |- ( ph -> A =/= B ) $.
    morlemj.bc $e |- ( ph -> B =/= C ) $.
    morlemj.ca $e |- ( ph -> C =/= A ) $.
    morlemj.o $e |- ( ph -> ( ( B - A ) F ( C - A ) ) e. ( 0 (,) _pi ) ) $.
    morlemj.j $e |- J
        = ( ( ( exp ` ( _i x. ( 2 x. X ) ) )
        x. ( exp ` ( _i x. ( 2 x. Y ) ) ) )
        x. ( exp ` ( _i x. ( 2 x. Z ) ) ) ) $.
    $( Let ` X ` , ` Y ` , ` Z ` be one third of the angles of a positively
       oriented triangle with vertices ` A ` , ` B ` , ` C ` .  The product
       ` J ` of the rotation coefficients for twice these angles is the
       rotation by ` ( 2 x. ( _pi / 3 ) ) ` , which is the basic cube root of
       unity ` ( bRoU `` 3 ) ` ; in particular it is a cube root of unity other
       than ` 1 ` .  (Contributed by JAG, 13-Oct-2026.) $)
    morlemj $p |- ( ph -> ( J = ( bRoU ` 3 ) /\ ( J ^ 3 ) = 1 /\ J =/= 1 ) )
      $=
      ( c3 cbru cfv wceq cexp co c1 wne ci c2 cpi cdiv cmul ce a1i cmin oveq12d
      caddc cc0 cioo cr elioore syl recnd ang180pos simp1d addcld simp2d cc 3cn
      wcel divdird oveq1d eqtrd eqcomd addassd addcomd simp3d 3eqtrd oveq2d 2cn
      divcld eqeltrd adddid ax-icn mulcld fveq2d efadd syl2anc 3nn bruval ax-mp
      3ne0 picn mulcomi oveq2i mul12i eqtri oveq1i mulcli divassi 3eqtri fveq2i
      cn eqtr4d bruvalexp wa simpr sq1 1p1e2 2p1e3 eqid bru3eq adantr eqtr3d ex
      necon3d mpd 3jca ) AHUDUEUFZUGHUDUHUIZUJUGHUJUKZAHULUMUNUDUOUIZUPUIZUPUIZ
      UQUFZYCAHULUMIUPUIZUPUIZUQUFULUMJUPUIZUPUIZUQUFUPUIZULUMKUPUIZUPUIZUQUFZU
      PUIZYIHYRUGAUCURAYIYRAYIYKYMVAUIZYPVAUIZUQUFZYRAYHYTUQAYHULYJYLVAUIZYOVAU
      IZUPUIZYTAYGUUCULUPAYGUMIJVAUIZKVAUIZUPUIZUUCAUUGYGAUUFYFUMUPAUUFEDUSUIFD
      USUIGUIZUDUOUIZFEUSUIDEUSUIGUIZUDUOUIZVAUIZDFUSUIEFUSUIGUIZUDUOUIZVAUIZUU
      HUUJVAUIZUUMVAUIZUDUOUIZYFAUUEUULKUUNVAAIUUIJUUKVAIUUIUGAMURZJUUKUGANURZU
      TKUUNUGAOURZUTAUURUUOAUURUUPUDUOUIZUUNVAUIUUOAUUPUUMUDAUUHUUJAUUHAUUHVBUN
      VCUIZVNUUHVDVNUBUUHVBUNVEVFVGZAUUJAUUJUVCVNZUUJVDVNAUVEUUMUVCVNZUUJUUMVAU
      IZUUHVAUIZUNUGZABCDEFGLPQRSTUAUBVHZVIUUJVBUNVEVFVGZVJAUUMAUVFUUMVDVNAUVEU
      VFUVIUVJVKUUMVBUNVEVFVGZUDVLVNAVMURZUDVBUKZAWPURZVOAUVBUULUUNVAAUUHUUJUDU
      VDUVKUVMUVOVOVPVQVRAUUQUNUDUOAUUQUUHUVGVAUIUVHUNAUUHUUJUUMUVDUVKUVLVSAUUH
      UVGUVDAUUJUUMUVKUVLVJVTAUVEUVFUVIUVJWAWBVPWBWCVRAUUGUMUUEUPUIZYOVAUIUUCAU
      MUUEKUMVLVNAWDURZAIJAIUUIVLUUSAUUHUDUVDUVMUVOWEWFZAJUUKVLUUTAUUJUDUVKUVMU
      VOWEWFZVJAKUUNVLUVAAUUMUDUVLUVMUVOWEWFZWGAUVPUUBYOVAAUMIJUVQUVRUVSWGVPVQV
      QWCAUUDULUUBUPUIZYPVAUIYTAULUUBYOULVLVNAWHURZAYJYLAUMIUVQUVRWIZAUMJUVQUVS
      WIZVJAUMKUVQUVTWIZWGAUWAYSYPVAAULYJYLUWBUWCUWDWGVPVQVQWJAUUAYSUQUFZYQUPUI
      ZYRAYSVLVNYPVLVNUUAUWGUGAYKYMAULYJUWBUWCWIZAULYLUWBUWDWIZVJAULYOUWBUWEWIY
      SYPWKWLAUWFYNYQUPAYKVLVNYMVLVNUWFYNUGUWHUWIYKYMWKWLVPVQVQVRVQYCYIUGAYCUMU
      NULUPUIZUPUIZUDUOUIZUQUFZYIUDXGVNZYCUWMUGWMUDWNWOUWLYHUQUWLULUMUNUPUIZUPU
      IZUDUOUIULUWOUDUOUIZUPUIYHUWKUWPUDUOUWKUMULUNUPUIZUPUIUWPUWJUWRUMUPUNULWQ
      WHWRWSUMULUNWDWHWQWTXAXBULUWOUDWHUMUNWDWQXCVMWPXDUWQYGULUPUMUNUDWDWQVMWPX
      DWSXEXFXAURXHZAYDYCUDUHUIZUJAHYCUDUHUWSVPUWTUJUGZAUWNUXAWMUDXIWOURVQAUVNY
      EUVOAHUJUDVBAHUJUGZUDVBUGAUXBXJZHUMUHUIZHVAUIZUJVAUIZUDVBUXCUXFUJUMUHUIZU
      JVAUIZUJVAUIZUDUXCUXEUXHUJVAUXCUXDUXGHUJVAUXCHUJUMUHAUXBXKZVPUXJUTVPUXIUD
      UGUXCUXIUMUJVAUIUDUXHUMUJVAUXHUJUJVAUIUMUXGUJUJVAXLXBXMXAXBXNXAURVQAUXFVB
      UGUXBAUXFYCUMUHUIZYCVAUIZUJVAUIZVBAUXEUXLUJVAAUXDUXKHYCVAAHYCUMUHUWSVPUWS
      UTVPUXMVBUGAYCYCXOXPURVQXQXRXSXTYAYB $.
  $}

  ${
    mul1subeqd.s $e |- ( ph -> S e. CC ) $.
    mul1subeqd.t $e |- ( ph -> T e. CC ) $.
    mul1subeqd.1 $e |- ( ph -> ( S x. T ) = U ) $.
    $( If ` ( S x. T ) = U ` , then ` ( S x. ( 1 - T ) ) = ( S - U ) ` .
       (Deduction form.)  (Contributed by JAG, 13-Oct-2026.) $)
    mul1subeqd $p |- ( ph -> ( S x. ( 1 - T ) ) = ( S - U ) ) $=
      ( c1 cmin co cmul 1cnd subdid mulridd oveq12d eqtrd ) ABHCIJKJBHKJZBCKJZI
      JBDIJABHCEALFMAQBRDIABENGOP $.
  $}

  ${
    cubm1d.s $e |- ( ph -> S e. CC ) $.
    $( The factorization of ` ( ( S ^ 3 ) - 1 ) ` over its root ` 1 ` .
       (Deduction form.)  (Contributed by JAG, 13-Oct-2026.) $)
    cubm1d $p |- ( ph -> ( ( S - 1 ) x. ( ( ( S ^ 2 ) + S ) + 1 ) )
        = ( ( S ^ 3 ) - 1 ) ) $=
      ( c1 cmin co c2 cexp caddc cmul c3 1cnd addcld subdird adddid a1i oveq12d
      sqcld eqtrd cc0 mulcomd wceq 2p1e3 oveq2i cn0 expp1d eqtr3d eqtr4d sqvald
      wcel 2nn0 eqcomd mulridd mullidd cc mulcld eqeltrd addassd addcomd subidd
      addsub4d oveq2d 3eqtrd subcld addridd ) ABDEFBGHFZBIFZDIFZJFZBKHFZVFIFZBI
      FZVHEFZVJDEFZAVIBVHJFZDVHJFZEFVMABDVHCALZAVGDAVFBABCRZCMZVQMZNAVOVLVPVHEA
      VOBVGJFZBDJFZIFVLABVGDCVSVQOAWAVKWBBIAWABVFJFZBBJFZIFVKABVFBCVRCOAWCVJWDV
      FIAWCVFBJFZVJABVFCVRUAABGDIFZHFZVJWEWGVJUBAWFKBHUCUDPABGCGUEUJAUKPUFUGZUH
      AVFWDABCUIULQSABCUMQSAVHVTUNQSAVMVNTIFZVNAVMVJVGIFZDVGIFZEFVNVGVGEFZIFWIA
      VLWJVHWKEAVJVFBAVJWEUOWHAVFBVRCUPUQZVRCURAVGDVSVQUSQAVJVGDVGWMVSVQVSVAAWL
      TVNIAVGVSUTVBVCAVNAVJDWMVQVDVESS $.
  $}

  ${
    morlemcyc.j $e |- ( ph -> J e. CC ) $.
    morlemcyc.c $e |- ( ph -> ( J ^ 3 ) = 1 ) $.
    morlemcyc.n $e |- ( ph -> J =/= 1 ) $.
    morlemcyc.s $e |- ( ph -> S e. CC ) $.
    $( For a cube root of unity ` J ` other than ` 1 ` , ` ( ( S ^ 3 ) - 1 ) `
       factors into the linear factors ` ( 1 - S ) ` , ` ( S - J ) ` and
       ` ( ( J ^ 2 ) - S ) ` , whose roots are the three cube roots of unity.
       (Contributed by JAG, 13-Oct-2026.) $)
    morlemcyc $p |- ( ph -> ( ( 1 - S ) x. ( ( S - J ) x. ( ( J ^ 2 ) - S ) ) )
        = ( ( S ^ 3 ) - 1 ) ) $=
      ( c1 cmin co c2 cexp cmul caddc cneg cc wcel wceq cc0 eqtrd mulsub adddid
      c3 sqcld syl22anc wn subne0d neneqd cubm1d oveq1d 1m1e0 a1i subcld addcld
      wo mul0ord mpbid ord mpd wb addeq0 syl2anc oveq2d mulneg2d mulridd negeqd
      1cnd eqtr3d sqvald eqcomd 2p1e3 oveq2i cn0 expp1d oveq12d addcomd addassd
      negdid negcld negsubd 3eqtrd eqtr4d negsubdi2d mulneg1d mulcld negnegd
      2nn0 ) AHBIJZBCIJCKLJZBIJMJZMJZBHIJZBKLJZBNJZHNJZMJZBUCLJHIJAWKWHWOOZMJWH
      WOMJZOZWPAWJWQWHMAWJBOZWMHNJZIJZWQAWJBWIMJBCMJNJZBBMJZWICMJZNJZIJZXBABPQZ
      CPQWIPQXHWJXGRGDACDUDZGBCWIBUAUEAXCWTXFXAIABWICNJZMJZXCWTABWICGXIDUBAXKBH
      OZMJZWTAXJXLBMAXJHNJZSRZXJXLRZACHIJZSRZUFXOAXQSACHDAVGZFUGUHAXRXOAXQXNMJZ
      SRXRXOUOAXTCUCLJZHIJZSACDUIAYBHHIJZSAYAHHIEUJYCSRAUKULTTAXQXNACHDXSUMAXJH
      AWICXIDUNZXSUNUPUQURUSAXJPQHPQXOXPUTYDXSXJHVAVBUQVCAXMBHMJZOWTABHGXSVDAYE
      BABGVEVFTTVHAXDWMXEHNAWMXDABGVIVJAXEYAHAYAXEACKHNJZLJZYAXEYGYARAYFUCCLVKV
      LULACKDKVMQAWGULVNVHVJETVOVOTAWQBXANJZOWTXAONJXBAWOYHABWMNJZHNJWOYHAYIWNH
      NABWMGABGUDZVPUJABWMHGYJXSVQVHVFABXAGAWMHYJXSUNZVRAWTXAABGVSYKVTWAWBVCAWH
      WOAHBXSGUMAWNHAWMBYJGUNXSUNZVDAWSWPOZOWPAWRYMAWLOZWOMJWRYMAYNWHWOMABHGXSW
      CUJAWLWOABHGXSUMZYLWDVHVFAWPAWLWOYOYLWEWFTWAABGUIT $.
  $}

  ${
    morlemne1.s $e |- ( ph -> S e. ( 0 (,) _pi ) ) $.
    $( A rotation by an angle ` S ` in the open interval ` ( 0 (,) _pi ) ` is
       not the identity: its coefficient ` ( exp `` ( _i x. S ) ) ` is not
       ` 1 ` .  (Contributed by JAG, 13-Oct-2026.) $)
    morlemne1 $p |- ( ph -> ( exp ` ( _i x. S ) ) =/= 1 ) $=
      ( ci cmul co ce cfv c1 wceq cim cc0 csin ccos caddc wcel cpi cr syl a1i
      cioo elioore recnd efival fveq2d recoscld resincld crim syl2anc eqtrd clt
      cc wbr sinq12gt0 gt0ne0d eqnetrd im1 eqcomi neeqtrd neneqd wi mtod neqned
      fveq2 ) ADBEFGHZIAVEIJZVEKHZIKHZJZAVGVHAVGLVHAVGBMHZLAVGBNHZDVJEFOFZKHZVJ
      AVEVLKABULPVEVLJABABLQUAFPZBRPCBLQUBSZUCBUDSUEAVKRPVJRPVMVJJABVOUFABVOUGV
      KVJUHUIUJAVJAVNLVJUKUMCBUNSUOUPLVHJAVHLUQURTUSUTVFVIVAAVEIKVDTVBVC $.
  $}

  ${
    morlemdne0.s $e |- ( ph -> S e. RR ) $.
    morlemdne0.t $e |- ( ph -> T e. RR ) $.
    morlemdne0.u $e |- ( ph -> U e. RR ) $.
    morlemdne0.ps $e |- ( ph -> 0 < S ) $.
    morlemdne0.pt $e |- ( ph -> 0 < T ) $.
    morlemdne0.pu $e |- ( ph -> 0 < U ) $.
    morlemdne0.1 $e |- ( ph -> ( ( S + T ) + U ) = ( _pi / 3 ) ) $.
    $( If ` S ` , ` T ` and ` U ` are positive reals summing to
       ` ( _pi / 3 ) ` , then 1 minus the product of
       ` ( exp `` ( _i x. ( 2 x. S ) ) ) ` and
       ` ( exp `` ( _i x. ( 2 x. T ) ) ) ` is nonzero: the rotation by
       ` ( 2 x. ( S + T ) ) ` is not the identity.  (Contributed by JAG,
       13-Oct-2026.) $)
    morlemdne0 $p |- ( ph
        -> ( 1 - ( ( exp ` ( _i x. ( 2 x. S ) ) )
        x. ( exp ` ( _i x. ( 2 x. T ) ) ) ) ) =/= 0 ) $=
      ( c2 cmul co wcel a1i cpi clt wbr c3 c1 ci ce 1cnd cc ax-icn recnd mulcld
      cfv efcld caddc adddid oveq2d eqtrd fveq2d wceq efadd syl2anc eqcomd cioo
      2cn cc0 w3a 2re readdcld remulcld 2pos addgt0d mulgt0d cdiv pire 3re 3ne0
      cr wne redivcld wb ltaddpos mpbid breqtrd crp 2rp ltmul2d 2lt3 pipos 3pos
      divgt0d elrpd ltmul1d 3cn divcan2d lttrd 3jca cxr 0xr rexrd elioo2 mpbird
      morlemne1 eqnetrd necomd subne0d ) AUAUBLBMNZMNZUCUIZUBLCMNZMNZUCUIZMNZAU
      DAXEXHAXDAUBXCUBUEOAUFPZALBLUEOAVAPZABEUGZUHZUHZUJAXGAUBXFXJALCXKACFUGZUH
      ZUHZUJUHAXIUAAXIUBLBCUKNZMNZMNZUCUIZUAAYAXIAYAXDXGUKNZUCUIZXIAXTYBUCAXTUB
      XCXFUKNZMNYBAXSYDUBMALBCXKXLXOULUMAUBXCXFXJXMXPULUNUOAXDUEOXGUEOYCXIUPXNX
      QXDXGUQURUNUSAXSAXSVBQUTNOZXSVNOZVBXSRSZXSQRSZVCZAYFYGYHALXRLVNOAVDPZABCE
      FVEZVFZALXRYJYKVBLRSAVGPABCEFHIVHVIAXSLQTVJNZMNZQYLALYMYJAQTQVNOAVKPZTVNO
      AVLPZTVBVOAVMPZVPZVFYOAXRYMRSXSYNRSAXRXRDUKNZYMRAVBDRSZXRYSRSZJADVNOXRVNO
      YTUUAVQGYKDXRVRURVSKVTAXRYMLYKYRLWAOAWBPWCVSAYNTYMMNZQRALTRSZYNUUBRSUUCAW
      DPALTYMYJYPAYMYRAQTYOYPVBQRSAWEPVBTRSAWFPWGWHWIVSAQTAQYOUGTUEOAWJPYQWKVTW
      LWMAVBWNOZQWNOYEYIVQUUDAWOPAQYOWPVBQXSWQURWRWSWTXAXB $.
  $}

  ${
    morlemclr.a $e |- ( ph -> A e. CC ) $.
    morlemclr.b $e |- ( ph -> B e. CC ) $.
    morlemclr.r $e |- ( ph -> R e. CC ) $.
    morlemclr.e $e |- ( ph -> E e. CC ) $.
    morlemclr.d $e |- ( ph -> D e. CC ) $.
    morlemclr.1 $e |- ( ph
        -> ( A + ( E x. ( ( B + ( D x. ( R - B ) ) ) - A ) ) ) = R ) $.
    $( Clearing the denominator of a fixed-point equation.  If the similarity
       about ` B ` with factor ` D ` , followed by the similarity about ` A `
       with factor ` E ` , fixes ` R ` , then ` ( R x. ( 1 - ( E x. D ) ) ) `
       is a combination of ` A ` and ` B ` .  No division is needed.
       (Contributed by JAG, 13-Oct-2026.) $)
    morlemclr $p |- ( ph -> ( R x. ( 1 - ( E x. D ) ) )
        = ( ( ( 1 - E ) x. A ) + ( E x. ( ( 1 - D ) x. B ) ) ) ) $=
      ( c1 cmul co cmin caddc mulcld eqtrd wceq mulridd mulcomd oveq12d addcomd
      1cnd subdid subcld addcld affineequiv4 mpbird oveq1d oveq2d eqtr3d adddid
      mulassd eqcomd addassd eqtr4d subaddd ) AEMFDNOZPONOZEUTENOZPOZMFPOZBNOZF
      MDPOZCNOZNOZQOZAVAEMNOZEUTNOZPOVCAEMUTIAUEZAFDJKRZUFAVJEVKVBPAEIUAAEUTIVM
      UBUCSAVCVITVBVIQOZETAEVNAEVIVBQOZVNABFVGDENOZQOZBPOZNOZQOZEVOABFCDECPOZNO
      ZQOZBPOZNOZQOVTEAWEVSBQAWDVRFNAWCVQBPAWCVQTWCWBCQOTACWBHADWAKAECIHUGRZUDA
      WCCEDACWBHWFUHHIKUIUJUKULULLUMAVTVEFVQNOZQOZVOAVTWHTVTVSBQOTABVSGAFVRJAVQ
      BAVGVPAVFCAMDVLKUGHRZADEKIRZUHZGUGRZUDAVTBVQFABVSGWLUHGWKJUIUJAWHVEVHVBQO
      ZQOVOAWGWMVEQAWGVHFVPNOZQOWMAFVGVPJWIWJUNAWNVBVHQAVBWNAFDEJKIUOUPULSULAVE
      VHVBAVDBAMFVLJUGGRZAFVGJWIRZAUTEVMIRZUQURSUMAVIVBAVEVHWOWPUHZWQUDSUPAEVBV
      IIWQWRUSUJS $.
  $}

  ${
    morlemka.e $e |- ( ph -> E e. CC ) $.
    morlemka.d $e |- ( ph -> D e. CC ) $.
    morlemka.g $e |- ( ph -> G e. CC ) $.
    morlemka.j $e |- ( ph -> J = ( ( E x. D ) x. G ) ) $.
    morlemka.c $e |- ( ph -> ( J ^ 3 ) = 1 ) $.
    morlemka.n $e |- ( ph -> J =/= 1 ) $.
    $( An identity used by ~ morlemlinalg to collect the terms in ` A ` .  Let
       ` E ` , ` D ` , ` G ` be complex numbers whose product ` J ` is a cube
       root of unity other than ` 1 ` .  Then a polynomial in ` E ` , ` D ` ,
       ` G ` and ` J ` with the factor ` ( 1 - E ) ` equals
       ` ( ( E ^ 3 ) - 1 ) ` .  (Contributed by JAG, 13-Oct-2026.) $)
    morlemka $p |- ( ph
        -> ( ( ( ( ( E ^ 2 ) x. D ) x. ( 1 - ( D x. G ) ) )
        x. ( ( ( J x. G ) x. ( 1 - ( E x. D ) ) )
        + ( ( J ^ 2 ) x. ( 1 - ( G x. E ) ) ) ) ) x. ( 1 - E ) )
        = ( ( E ^ 3 ) - 1 ) ) $=
      ( cexp co cmul c1 cmin mulcld eqtrd oveq2d 3eqtrd eqeltrd mulassd mulcomd
      c2 caddc c3 cc eqcomd sqvald mul1subeqd sqcld eqidd oveq12d npncand mul4d
      oveq1d eqtr4d 1cnd subcld mul12d wceq 2p1e3 oveq2i a1i wcel expp1d eqtr3d
      cn0 2nn0 mulridd morlemcyc ) ACUDLMZBNMZOBDNMZPMZNMZEDNMZOCBNMZPMNMZEUDLM
      ZODCNMZPMNMZUEMZNMZOCPMZNMCEPMZVTCPMZNMZWENMWEWHNMCUFLMOPMAWDWHWENAWDCVTN
      MZVOOCENMZPMZNMZNMZCVONMZVTWKNMZNMWHAWDVPVQWKNMZNMVMVQNMZWLNMWMAWCWPVPNAW
      CVQVQWJNMZPMZWPAWCVQVTWANMZPMZWSAWCVQVTPMZVTWTPMZUEMXAAVSXBWBXCUEAVQVRVTA
      EDAEVRDNMZUGIAVRDACBFGQZHQUAZHQZXEAVQVRNMEDVRNMZNMEENMZVTAEDVRXFHXEUBAXHE
      ENAXHXDEADVRHXEUCAEXDIUHZRSAVTXIAEXFUIZUHZTUJAVTWAWTAEXFUKZADCHFQZAWTULUJ
      UMAVQVTWTXGXMAVTWAXMXNQUNRAWTWRVQPAWTXIWANMVQECNMZNMWRAVTXIWANXKUPAEEDCXF
      XFHFUOAXOWJVQNAECXFFUCSTSRAVQWJWRXGACEFXFQZAWRULUJUQSAVMVOVQWKAVLBACFUKGQ
      AOVNAURZABDGHQZUSZXGAOWJXQXPUSZUOAWQWIWLNAWQCVRNMZVQNMCVRVQNMZNMWIAVMYAVQ
      NAVMCCNMZBNMYAAVLYCBNACFUIUPACCBFFGUBRUPACVRVQFXEXGUBAYBVTCNAYBEXDNMXIVTA
      VREDXEXFHUTAXDEENXJSXLTSTUPTACVTVOWKFXMXSXTUOAWNWFWOWGNACVNEFXRACVNNMZXDE
      AXDYDACBDFGHUBUHXJRUJAVTWJCXMXPAVTWJNMCVTENMZNMCONMCAVTCEXMFXFUTAYEOCNAYE
      EUFLMZOAYFYEAEUDOUEMZLMZYFYEYHYFVAAYGUFELVBVCVDAEUDXFUDVHVEAVIVDVFVGUHJRS
      ACFVJTUJUMTUPAWHWEAWFWGACEFXFUSAVTCXMFUSQAOCXQFUSUCACEXFJKFVKT $.
  $}

  ${
    morlemkb.e $e |- ( ph -> E e. CC ) $.
    morlemkb.d $e |- ( ph -> D e. CC ) $.
    morlemkb.g $e |- ( ph -> G e. CC ) $.
    morlemkb.j $e |- ( ph -> J = ( ( E x. D ) x. G ) ) $.
    morlemkb.c $e |- ( ph -> ( J ^ 3 ) = 1 ) $.
    morlemkb.n $e |- ( ph -> J =/= 1 ) $.
    $( An identity used by ~ morlemlinalg to collect the terms in ` B ` .  Let
       ` E ` , ` D ` , ` G ` be complex numbers whose product ` J ` is a cube
       root of unity other than ` 1 ` .  Then a polynomial in ` E ` , ` D ` ,
       ` G ` and ` J ` with the factor ` ( 1 - D ) ` equals
       ` ( ( E ^ 3 ) x. ( ( D ^ 3 ) - 1 ) ) ` .  (Contributed by JAG,
       13-Oct-2026.) $)
    morlemkb $p |- ( ph
        -> ( ( ( ( ( E ^ 2 ) x. D ) x. ( 1 - ( G x. E ) ) )
        x. ( ( 1 - ( E x. D ) )
        + ( ( 1 - ( D x. G ) ) x. ( ( J ^ 2 ) x. E ) ) ) ) x. ( 1 - D ) )
        = ( ( E ^ 3 ) x. ( ( D ^ 3 ) - 1 ) ) ) $=
      ( cexp co cmul c1 cmin c3 mulcld subcld mulassd c2 caddc cc eqeltrd sqcld
      1cnd mulcomd eqcomd eqtrd oveq2d wceq 2p1e3 oveq2i a1i wcel expp1d eqtr3d
      cn0 3eqtrd mul1subeqd addcomd npncand oveq1d subdid eqtr4d mul32d oveq12d
      2nn0 3nn0 expcld morlemcyc ) ACUALMZBNMZODCNMZPMZNMZOCBNMZPMZOBDNMZPMZEUA
      LMZCNMZNMZUBMZNMZOBPMZNMCQLMZBEPMZWABPMZNMZNMZWFNMWGWJWFNMZNMWGBQLMOPMZNM
      AWEWKWFNAWEVPCWINMZNMZWGWHNMZWINMZWKAWDWNVPNAWDCWANMZVQPMZWNAWDWBVQPMZWSA
      WDVRWBOPMZUBMXAVRUBMWTAWCXAVRUBAWCWBVTNMXAAVTWBAOVSAUFZABDGHRZSAWACAEAEVQ
      DNMZUCIAVQDACBFGRZHRUDZUEZFRZUGAWBVSOXHXCAWBVSNMWACVSNMZNMWAENMZOAWACVSXG
      FXCTAXIEWANAXIXDEAXDXIACBDFGHTUHAEXDIUHUIZUJAXJEQLMZOAXLXJAEUAOUBMZLMZXLX
      JXNXLUKAXMQELULUMUNAEUAXFUAURUOAVHUNZUPUQUHJUIUSUTUIUJAVRXAAOVQXBXESAWBOX
      HXBSVAAWBOVQXHXBXEVBUSAWBWRVQPAWACXGFUGVCUIACWABFXGGVDVEUJAVPCNMZWINMWOWQ
      AVPCWIAVMVOAVLBACFUEZGRAOVNXBADCHFRZSZRFAWABXGGSZTAXPWPWINAXPVLBVONMZNMZC
      NMVLCNMZYANMWPAVPYBCNAVLBVOXQGXSTVCAVLYACXQABVOGXSRFVFAYCWGYAWHNAWGYCACXM
      LMZWGYCYDWGUKAXMQCLULUMUNACUAFXOUPUQUHABVNEGXRABVNNMZXIEAVSCNMYEXIABDCGHF
      TAVSCXCFUGUQXKUIUTVGUSVCUQAWGWHWIACQFQURUOAVIUNVJZABEGXFSZXTTUSVCAWGWJWFY
      FAWHWIYGXTRZAOBXBGSZTAWLWMWGNAWLWFWJNMWMAWJWFYHYIUGABEXFJKGVKUIUJUS $.
  $}

  ${
    morlemkc.e $e |- ( ph -> E e. CC ) $.
    morlemkc.d $e |- ( ph -> D e. CC ) $.
    morlemkc.g $e |- ( ph -> G e. CC ) $.
    morlemkc.gn $e |- ( ph -> G =/= 0 ) $.
    morlemkc.j $e |- ( ph -> J = ( ( E x. D ) x. G ) ) $.
    morlemkc.c $e |- ( ph -> ( J ^ 3 ) = 1 ) $.
    morlemkc.n $e |- ( ph -> J =/= 1 ) $.
    $( An identity used by ~ morlemlinalg to collect the terms in ` C ` .  Let
       ` E ` , ` D ` , ` G ` be complex numbers, ` G ` nonzero, whose product
       ` J ` is a cube root of unity other than ` 1 ` .  Then a polynomial in
       ` E ` , ` D ` , ` G ` and ` J ` with the factor ` ( 1 - G ) ` equals
       ` ( 1 - ( ( E ^ 3 ) x. ( D ^ 3 ) ) ) ` .  (Contributed by JAG,
       13-Oct-2026.) $)
    morlemkc $p |- ( ph
        -> ( ( ( ( ( E ^ 2 ) x. D ) x. ( 1 - ( E x. D ) ) )
        x. ( ( ( 1 - ( G x. E ) ) x. D ) + ( ( 1 - ( D x. G ) ) x. J ) ) )
        x. ( 1 - G ) ) = ( 1 - ( ( E ^ 3 ) x. ( D ^ 3 ) ) ) ) $=
      ( cexp co cmul c1 cmin c3 mulcld eqtrd c2 caddc sqcld 1cnd subcld eqeltrd
      cc addcld cn0 wcel a1i expcld cz 3z expne0d mulcomd mulassd eqtr3d eqcomd
      mul1subeqd eqidd oveq12d npncand mul12d oveq2d 3eqtrd eqtr4d mul4d oveq1d
      3nn0 sqvald sqmuld wceq 2p1e3 oveq2i 2nn0 expp1d mullidd morlemcyc subdid
      mulridd mulexpd mulcanad ) ACUAMNZBONZPCBONZQNZONZPDCONZQNZBONZPBDONZQNZE
      ONZUBNZONZPDQNZONZPCRMNZBRMNZONZQNZDRMNZAWPWQAWHWOAWEWGAWDBACFUCZGSZAPWFA
      UDZACBFGSZUEZSAWKWNAWJBAPWIXFADCHFSZUEZGSAWMEAPWLXFABDGHSZUEZAEWFDONZUGJA
      WFDXGHSUFZSUHSAPDXFHUEZSAPXAXFAWSWTACRFRUIUJAVJUKZULABRGXPULSZUEADRHXPULZ
      ADRHIRUMUJAUNUKUOAXCWRONZXCPQNZXCXBONZAXSXCWEBONZWGPEDONZQNZONZONZWQONZON
      ZXTAWRYGXCOAWPYFWQOAWPWHBYDONZONYFAWOYIWHOAWOBBYCONZQNZYIAWOBEQNZEEWLONZQ
      NZUBNBYMQNYKAWKYLWNYNUBAWKBWJONYLAWJBXJGUPABWIEGXIABWIONZCWLONZEAWLCONYOY
      PABDCGHFUQAWLCXKFUPURAYPXMEAXMYPACBDFGHUQUSAEXMJUSZTTUTTAWNEWMONYNAWMEXLX
      NUPAEWLYMXNXKAYMVAUTTVBABEYMGXNAEWLXNXKSVCAYMYJBQAEBDXNGHVDVEVFABYCYJGAED
      XNHSZAYJVAUTVGVEAWEWGBYDXEXHGAPYCXFYRUEZVHTVIVEAXCYFONZWQONZYHXTAXCYFWQXR
      AYBYEAWEBXEGSZAWGYDXHYSSZSXOUQAUUADEQNZEUAMNZDQNZONZWQONWQUUGONXTAYTUUGWQ
      OAXCYBONZYEONZYTUUGAXCYBYEXRUUBUUCUQAUUIDUUEONZYEONDWGONZUUEYDONZONUUGAUU
      HUUJYEOAUUHXCWDBUAMNZONZONZUUJAYBUUNXCOAYBWDBBONZONUUNAWDBBXDGGUQAUUMUUPW
      DOABGVKVEVGVEAUUJUUNXCONZUUOAUUJDUUNDUAMNZONZONUUNDUURONZONUUQAUUEUUSDOAU
      UEXMUAMNWFUAMNZUURONUUSAEXMUAMJVIAWFDXGHVLAUVAUUNUUROACBFGVLVIVFVEADUUNUU
      RHAWDUUMXDABGUCSZADHUCZVDAUUTXCUUNOAUUTUURDONZXCADUURHUVCUPADUAPUBNZMNZXC
      UVDUVFXCVMAUVERDMVNVOUKADUAHUAUIUJAVPUKZVQURVGVEVFAUUNXCUVBXRUPTVGVIADUUE
      WGYDHAEXNUCZXHYSVHAUUKUUDUULUUFOADWFEHXGADWFONXMEADWFHXGUPYQTUTAUUEYCDUVH
      YRAUUEEONZDONZUUEYCONDAUUEEDUVHXNHUQAUVJPDONDAUVIPDOAUVIERMNZPAUVKUVIAEUV
      EMNZUVKUVIUVLUVKVMAUVEREMVNVOUKAEUAXNUVGVQURUSKTVIADHVRTURUTVBVFURVIAUUGW
      QAUUDUUFADEHXNUEAUUEDUVHHUESXOUPADEXNKLHVSVFURTAYAXCPONZXCXAONZQNXTAXCPXA
      XRXFXQVTAUVMXCUVNPQAXCXRWAAUVNXAXCONZPAXCXAXRXQUPAUVKUVOPAUVKXMRMNWFRMNZX
      CONUVOAEXMRMJVIAWFDRXGHXPWBAUVPXAXCOACBRFGXPWBVIVFKURTVBTVGWC $.
  $}

  ${
    morlemlinalg.a $e |- ( ph -> A e. CC ) $.
    morlemlinalg.b $e |- ( ph -> B e. CC ) $.
    morlemlinalg.c $e |- ( ph -> C e. CC ) $.
    morlemlinalg.p $e |- ( ph -> P e. CC ) $.
    morlemlinalg.q $e |- ( ph -> Q e. CC ) $.
    morlemlinalg.r $e |- ( ph -> R e. CC ) $.
    morlemlinalg.e $e |- ( ph -> E e. CC ) $.
    morlemlinalg.d $e |- ( ph -> D e. CC ) $.
    morlemlinalg.g $e |- ( ph -> G e. CC ) $.
    morlemlinalg.en $e |- ( ph -> E =/= 0 ) $.
    morlemlinalg.dn $e |- ( ph -> D =/= 0 ) $.
    morlemlinalg.gn $e |- ( ph -> G =/= 0 ) $.
    morlemlinalg.j $e |- ( ph -> J = ( ( E x. D ) x. G ) ) $.
    morlemlinalg.cu $e |- ( ph -> ( J ^ 3 ) = 1 ) $.
    morlemlinalg.n $e |- ( ph -> J =/= 1 ) $.
    morlemlinalg.n1 $e |- ( ph -> ( 1 - ( D x. G ) ) =/= 0 ) $.
    morlemlinalg.n2 $e |- ( ph -> ( 1 - ( G x. E ) ) =/= 0 ) $.
    morlemlinalg.n3 $e |- ( ph -> ( 1 - ( E x. D ) ) =/= 0 ) $.
    morlemlinalg.1 $e |- ( ph
        -> ( A + ( E x. ( ( B + ( D x. ( R - B ) ) ) - A ) ) ) = R ) $.
    morlemlinalg.2 $e |- ( ph
        -> ( B + ( D x. ( ( C + ( G x. ( P - C ) ) ) - B ) ) ) = P ) $.
    morlemlinalg.3 $e |- ( ph
        -> ( C + ( G x. ( ( A + ( E x. ( Q - A ) ) ) - C ) ) ) = Q ) $.
    morlemlinalg.4 $e |- ( ph
        -> ( A
        + ( ( E ^ 3 )
        x. ( ( B
        + ( ( D ^ 3 ) x. ( ( C + ( ( G ^ 3 ) x. ( 0 - C ) ) ) - B ) ) )
        - A ) ) ) = 0 ) $.
    $( The algebraic step of the rotation proof of Morley's theorem, using
       field operations only.  Let ` E ` , ` D ` , ` G ` be nonzero complex
       numbers whose product ` J ` is a cube root of unity other than ` 1 ` ,
       and no product of two of them equal to ` 1 ` .  Let ` R ` , ` P ` ,
       ` Q ` be fixed by the composite similarities about ` A ` and ` B ` ,
       about ` B ` and ` C ` , and about ` C ` and ` A ` , with factors ` E ` ,
       ` D ` and ` G ` about ` A ` , ` B ` and ` C ` .  If the similarities
       about ` C ` , ` B ` and ` A ` with the cubes of these factors compose to
       a map fixing ` 0 ` , then
       ` ( ( P + ( J x. Q ) ) + ( ( J ^ 2 ) x. R ) ) = 0 ` .  (Contributed by
       JAG, 13-Oct-2026.) $)
    morlemlinalg $p |- ( ph -> ( ( P + ( J x. Q ) ) + ( ( J ^ 2 ) x. R ) )
        = 0 ) $=
      ( c2 cexp co cmul c1 cmin caddc cc0 wceq c3 cneg sqcld mulcld 1cnd subcld
      cc eqeltrd addcld adddid mulassd oveq2d mul4d eqtr3d eqtr4d 3eqtrd oveq1d
      mulcomd morlemclr eqcomd mul32d oveq12d addassd addcomd morlemkc morlemka
      eqtrd add4d adddird morlemkb cn0 wcel 3nn0 a1i expcld negsubdi2d mulneg1d
      mulneg2d negdid mulexpd mul1subeqd affineequiv4 mpbird 0cnd mul01d negeqd
      addridd neg0 cz 2z expne0d mulne0d mulcand mpbid ) AIUNUOUPZEUQUPZUREJUQU
      PZUSUPZURJIUQUPZUSUPZUQUPZURIEUQUPZUSUPZUQUPZUQUPZFKGUQUPZUTUPZKUNUOUPZHU
      QUPZUTUPZUQUPZYGVAUQUPZVBYLVAVBAYMVAYNAYMIVCUOUPZEVCUOUPZUQUPZURUSUPZDUQU
      PZVDZURYOUSUPZBUQUPZVDZUTUPZYOURYPUSUPZUQUPZCUQUPZVDZUTUPZVAAYMURYQUSUPZD
      UQUPZYOURUSUPZBUQUPZUTUPZYOYPURUSUPZUQUPZCUQUPZUTUPZUUIAYMXRYEUQUPZYBEUQU
      PZUQUPZURJUSUPZDUQUPZUQUPZUUSXTKUQUPZUQUPZUVCUQUPZUTUPZXRXTUQUPZKJUQUPZYE
      UQUPZUQUPZURIUSUPZBUQUPZUQUPZUVIYJYBUQUPZUQUPZUVNUQUPZUTUPZUTUPZXRYBUQUPZ
      YEUQUPZUREUSUPZCUQUPZUQUPZUWAXTYJIUQUPZUQUPZUQUPZUWDUQUPZUTUPZUTUPZUURAYM
      UWEUVDUTUPZUVGUVOUTUPZUTUPZUVRUWIUTUPZUTUPZUWKAYMYGYIUQUPZYGYKUQUPZUTUPUW
      PAYGYIYKAXRYFAXQEAIRVEZSVFZAYCYEAXTYBAURXSAVGZAEJSTVFVHZAURYAUXAAJITRVFVH
      ZVFZAURYDUXAAIERSVFZVHZVFZVFZAFYHOAKGAKYDJUQUPZVIUDAYDJUXETVFVJZPVFZVKZAY
      JHAKUXJVEZQVFZVLAUWQUWNUWRUWOUTAUWQYGFUQUPZYGYHUQUPZUTUPUWNAYGFYHUXHOUXKV
      LAUXOUWLUXPUWMUTAUXOUWBUWDEUVCUQUPZUTUPZUQUPZUWEUWBUXQUQUPZUTUPUWLAUXOUWB
      XTUQUPZFUQUPUWBXTFUQUPZUQUPUXSAYGUYAFUQAYGXRXTYBYEUQUPZUQUPZUQUPZUWAXTYEU
      QUPZUQUPZUYAAYFUYDXRUQAXTYBYEUXBUXCUXFVMVNAUVIUYCUQUPUYEUYGAXRXTUYCUWTUXB
      AYBYEUXCUXFVFVMAXRXTYBYEUWTUXBUXCUXFVOVPAUYGUWAYEXTUQUPZUQUPUYAAUYFUYHUWA
      UQAXTYEUXBUXFVTVNAUWAYEXTAXRYBUWTUXCVFZUXFUXBVMVQVRVSAUWBXTFAUWAYEUYIUXFV
      FZUXBOVMAUYBUXRUWBUQAUYBFXTUQUPUXRAXTFUXBOVTACDJFEMNOSTUKWAWIVNVRAUWBUWDU
      XQUYJAUWCCAUREUXASVHZMVFZAEUVCSAUVBDAURJUXATVHZNVFZVFVLAUXTUVDUWEUTAUWBEU
      QUPZUVCUQUPUXTUVDAUWBEUVCUYJSUYNVMAUYOUVAUVCUQAUYOUWAYEEUQUPUQUPUVAAUWAYE
      EUYIUXFSVMAXRYBYEEUWTUXCUXFSVOWIVSVPVNVRAUXPUVFUVCJUVNUQUPZUTUPZUQUPZUVGU
      VFUYPUQUPZUTUPUWMAUXPUVFYBGUQUPZUQUPZUYRAUXPYGKUQUPZGUQUPZUVFYBUQUPZGUQUP
      VUAAVUCUXPAYGKGUXHUXJPVMWBAVUBVUDGUQAVUBUUSXTUQUPZYBUQUPZKUQUPVUEKUQUPZYB
      UQUPVUDAYGVUFKUQAYGUUSYCUQUPZVUFAYGXRYEYCUQUPZUQUPVUHAYFVUIXRUQAYCYEUXDUX
      FVTVNAXRYEYCUWTUXFUXDVMVQAUUSXTYBAXRYEUWTUXFVFZUXBUXCVMVQVSAVUEYBKAUUSXTV
      UJUXBVFUXCUXJWCAVUGUVFYBUQAUUSXTKVUJUXBUXJVMVSVRVSAUVFYBGAUUSUVEVUJAXTKUX
      BUXJVFZVFZUXCPVMVRAUYTUYQUVFUQAUYTGYBUQUPUYQAYBGUXCPVTADBIGJNLPTRULWAWIVN
      WIAUVFUVCUYPVULUYNAJUVNTAUVMBAURIUXARVHZLVFZVFVLAUYSUVOUVGUTAUVFJUQUPZUVN
      UQUPUYSUVOAUVFJUVNVULTVUNVMAVUOUVLUVNUQAVUOUVIYEKUQUPZUQUPZJUQUPUVIVUPJUQ
      UPZUQUPUVLAUVFVUQJUQAXRYEXTKUWTUXFUXBUXJVOVSAUVIVUPJAXRXTUWTUXBVFZAYEKUXF
      UXJVFTVMAVURUVKUVIUQAVURYEUVJUQUPUVKAYEKJUXFUXJTVMAYEUVJUXFAKJUXJTVFZVTWI
      VNVRVSVPVNVRWDWIAUWRUVQUVNIUWDUQUPZUTUPZUQUPZUVRUVQVVAUQUPZUTUPUWOAUWRUVQ
      YEHUQUPZUQUPZVVCAUWRYGYJUQUPZHUQUPZUVQYEUQUPZHUQUPVVFAVVHUWRAYGYJHUXHUXMQ
      VMWBAVVGVVIHUQAVVGUVIYBUQUPZYEUQUPZYJUQUPVVJYJUQUPZYEUQUPVVIAYGVVKYJUQAYG
      XRYCUQUPZYEUQUPZVVKAVVNYGAXRYCYEUWTUXDUXFVMWBAVVJVVMYEUQAXRXTYBUWTUXBUXCV
      MVSVQVSAVVJYEYJAUVIYBVUSUXCVFUXFUXMWCAVVLUVQYEUQAVVLUVIYBYJUQUPZUQUPUVQAU
      VIYBYJVUSUXCUXMVMAVVOUVPUVIUQAYBYJUXCUXMVTVNWIVSVRVSAUVQYEHAUVIUVPVUSAYJY
      BUXMUXCVFZVFZUXFQVMVRAVVEVVBUVQUQAVVEHYEUQUPVVBAYEHUXFQVTABCEHILMQRSUJWAW
      IVNWIAUVQUVNVVAVVQVUNAIUWDRUYLVFVLAVVDUWIUVRUTAUVQIUQUPZUWDUQUPVVDUWIAUVQ
      IUWDVVQRUYLVMAVVRUWHUWDUQAVVRUVIUVPIUQUPZUQUPUVIYBUWFUQUPZUQUPUWHAUVIUVPI
      VUSVVPRVMAVVSVVTUVIUQAVVSUWFYBUQUPVVTAYJYBIUXMUXCRWCAUWFYBAYJIUXMRVFZUXCV
      TWIVNAXRXTYBUWFUWTUXBUXCVWAVOVRVSVPVNVRWDWIAUWPUVHUVOUTUPZUWEUTUPZUWOUTUP
      VWBUVRUTUPZUWJUTUPUWKAUWNVWCUWOUTAUWNUWEVWBUTUPZVWCAUWNUWEUVDUWMUTUPZUTUP
      VWEAUWEUVDUWMAUWBUWDUYJUYLVFZAUVAUVCAUUSUUTVUJAYBEUXCSVFZVFZUYNVFZAUVGUVO
      AUVFUVCVULUYNVFZAUVLUVNAUVIUVKVUSAUVJYEVUTUXFVFZVFZVUNVFZVKWEAVWFVWBUWEUT
      AVWBVWFAUVDUVGUVOVWJVWKVWNWEWBVNWIAUWEVWBVWGAUVHUVOAUVDUVGVWJVWKVKZVWNVKZ
      WFWIVSAVWBUWEUVRUWIVWPVWGAUVQUVNVVQVUNVFZAUWHUWDAUWAUWGUYIAXTUWFUXBVWAVFZ
      VFZUYLVFWJAVWDUVTUWJUTAUVHUVOUVRVWOVWNVWQWEVSVRWIAUVTUUNUWJUUQUTAUVHUUKUV
      SUUMUTAUUSUUTUVEUTUPZUQUPZUVCUQUPZUVHUUKAVXBUVAUVFUTUPZUVCUQUPUVHAVXAVXCU
      VCUQAUUSUUTUVEVUJVWHVUKVLVSAUVAUVFUVCVWIVULUYNWKWIAVXAUVBUQUPZDUQUPVXBUUK
      AVXAUVBDAUUSVWTVUJAUUTUVEVWHVUKVKVFUYMNVMAVXDUUJDUQAEIJKRSTUCUDUEUFWGVSVP
      VPAUVIUVKUVPUTUPZUQUPZUVNUQUPZUVSUUMAVXGUVLUVQUTUPZUVNUQUPUVSAVXFVXHUVNUQ
      AUVIUVKUVPVUSVWLVVPVLVSAUVLUVQUVNVWMVVQVUNWKWIAVXFUVMUQUPZBUQUPVXGUUMAVXF
      UVMBAUVIVXEVUSAUVKUVPVWLVVPVKVFVUMLVMAVXIUULBUQAEIJKRSTUDUEUFWHVSVPVPWDAU
      WAYEUWGUTUPZUQUPZUWDUQUPZUWJUUQAVXLUWBUWHUTUPZUWDUQUPUWJAVXKVXMUWDUQAUWAY
      EUWGUYIUXFVWRVLVSAUWBUWHUWDUYJVWSUYLWKWIAVXKUWCUQUPZCUQUPVXLUUQAVXKUWCCAU
      WAVXJUYIAYEUWGUXFVWRVKVFUYKMVMAVXNUUPCUQAEIJKRSTUDUEUFWLVSVPVPWDWIAUUNUUD
      UUQUUHUTAUUKYTUUMUUCUTAUUKYRVDZDUQUPYTAUUJVXODUQAVXOUUJAYQURAYOYPAIVCRVCW
      MWNAWOWPZWQZAEVCSVXPWQZVFZUXAWRWBVSAYRDAYQURVXSUXAVHZNWSWIAUUMUUAVDZBUQUP
      UUCAUULVYABUQAVYAUULAURYOUXAVXQWRWBVSAUUABAURYOUXAVXQVHZLWSWIWDAUUQUUFVDZ
      CUQUPUUHAUUPVYCCUQAUUPYOUUEVDZUQUPVYCAUUOVYDYOUQAVYDUUOAURYPUXAVXRWRWBVNA
      YOUUEVXQAURYPUXAVXRVHZWTWIVSAUUFCAYOUUEVXQVYEVFZMWSWIWDWIAUUIYSUUBUTUPZUU
      GUTUPZVDZVAAUUIVYGVDZUUHUTUPVYIAUUDVYJUUHUTAVYJUUDAYSUUBAYRDVXTNVFZAUUABV
      YBLVFZXAWBVSAVYGUUGAYSUUBVYKVYLVKAUUFCVYFMVFZXAVQAVYIVAVDZVAAVYHVAAVYHUUB
      UUGYSUTUPZUTUPZVAAVYHUUBYSUTUPZUUGUTUPUUBYSUUGUTUPZUTUPVYPAVYGVYQUUGUTAYS
      UUBVYKVYLWFVSAUUBYSUUGVYLVYKVYMWEAVYRVYOUUBUTAYSUUGVYKVYMWFVNVRAUUBYOUUEC
      UQUPZYPURJVCUOUPZUSUPZDUQUPZUQUPZUTUPZUQUPZUTUPZVYPVAAWUEVYOUUBUTAWUEUUGY
      QWUAUQUPZDUQUPZUTUPZVYOAWUEYOVYSUQUPZYOWUCUQUPZUTUPWUIAYOVYSWUCVXQAUUECVY
      EMVFZAYPWUBVXRAWUADAURVYTUXAAJVCTVXPWQZVHZNVFZVFZVLAWUJUUGWUKWUHUTAUUGWUJ
      AYOUUECVXQVYEMVMWBAWUHWUKAWUHYQWUBUQUPWUKAYQWUADVXSWUNNVMAYOYPWUBVXQVXRWU
      OVMWIWBWDWIAWUHYSUUGUTAWUGYRDUQAYQVYTURVXSWUMAYQVYTUQUPZKVCUOUPZURAWURWUQ
      AWURUXIVCUOUPZWUQAKUXIVCUOUDVSAWUSYDVCUOUPZVYTUQUPWUQAYDJVCUXETVXPXBAWUTY
      QVYTUQAIEVCRSVXPXBVSWIWIWBUEWIXCVSVNWIVNABYOWUDBUSUPZUQUPZUTUPZWUFVAAWVCW
      UFVBWVCWVBBUTUPVBABWVBLAYOWVAVXQAWUDBAVYSWUCWULWUPVKZLVHVFZWFAWVCBWUDYOAB
      WVBLWVEVKLWVDVXQXDXEABYOCYPDVYTVADUSUPZUQUPZUTUPZCUSUPZUQUPZUTUPZBUSUPZUQ
      UPZUTUPWVCVAAWVMWVBBUTAWVLWVAYOUQAWVKWUDBUSAWVKCYPWUBCUSUPZUQUPZUTUPZWUDA
      WVJWVOCUTAWVIWVNYPUQAWVHWUBCUSAWVHWUBVYTVAUQUPZUTUPZWUBVAUTUPWUBAWVHWVRVB
      WVHWVGDUTUPVBADWVGNAVYTWVFWUMAVADAXFZNVHVFZWFAWVHDVAVYTADWVGNWVTVKNWVSWUM
      XDXEAWVQVAWUBUTAVYTWUMXGVNAWUBWUOXIVRVSVNVNAWVPWUDVBWVPWVOCUTUPVBACWVOMAY
      PWVNVXRAWUBCWUOMVHVFZWFAWVPCWUBYPACWVOMWWAVKMWUOVXRXDXEWIVSVNVNUMVPVPVPWI
      XHVYNVAVBAXJWPWIWIWIAYNVAAYGUXHXGWBWIAYLVAYGAYIYKUXLUXNVKWVSUXHAXRYFUWTUX
      GAXQEUWSSAIUNRUAUNXKWNAXLWPXMUBXNAYCYEUXDUXFAXTYBUXBUXCUGUHXNUIXNXNXOXP
      $.
  $}

  ${
    $d A x y $.  $d B x y $.  $d C x y $.  $d P x y $.  $d Q x y $.
    $d R x y $.
    morlemlin.f $e |- F
        = ( x e. ( CC \ { 0 } ) , y e. ( CC \ { 0 } )
        |-> ( Im ` ( log ` ( y / x ) ) ) ) $.
    morlemlin.x $e |- X = ( ( ( B - A ) F ( C - A ) ) / 3 ) $.
    morlemlin.y $e |- Y = ( ( ( C - B ) F ( A - B ) ) / 3 ) $.
    morlemlin.z $e |- Z = ( ( ( A - C ) F ( B - C ) ) / 3 ) $.
    morlemlin.a $e |- ( ph -> A e. CC ) $.
    morlemlin.b $e |- ( ph -> B e. CC ) $.
    morlemlin.c $e |- ( ph -> C e. CC ) $.
    morlemlin.p $e |- ( ph -> P e. CC ) $.
    morlemlin.q $e |- ( ph -> Q e. CC ) $.
    morlemlin.r $e |- ( ph -> R e. CC ) $.
    morlemlin.ab $e |- ( ph -> A =/= B ) $.
    morlemlin.bc $e |- ( ph -> B =/= C ) $.
    morlemlin.ca $e |- ( ph -> C =/= A ) $.
    morlemlin.ra $e |- ( ph -> R =/= A ) $.
    morlemlin.rb $e |- ( ph -> R =/= B ) $.
    morlemlin.pb $e |- ( ph -> P =/= B ) $.
    morlemlin.pc $e |- ( ph -> P =/= C ) $.
    morlemlin.qc $e |- ( ph -> Q =/= C ) $.
    morlemlin.qa $e |- ( ph -> Q =/= A ) $.
    morlemlin.o $e |- ( ph -> ( ( B - A ) F ( C - A ) ) e. ( 0 (,) _pi ) ) $.
    morlemlin.1 $e |- ( ph -> ( ( B - A ) F ( R - A ) ) = X ) $.
    morlemlin.2 $e |- ( ph -> ( ( Q - A ) F ( C - A ) ) = X ) $.
    morlemlin.3 $e |- ( ph -> ( ( C - B ) F ( P - B ) ) = Y ) $.
    morlemlin.4 $e |- ( ph -> ( ( R - B ) F ( A - B ) ) = Y ) $.
    morlemlin.5 $e |- ( ph -> ( ( A - C ) F ( Q - C ) ) = Z ) $.
    morlemlin.6 $e |- ( ph -> ( ( P - C ) F ( B - C ) ) = Z ) $.
    morlemlin.j $e |- J
        = ( ( ( exp ` ( _i x. ( 2 x. X ) ) )
        x. ( exp ` ( _i x. ( 2 x. Y ) ) ) )
        x. ( exp ` ( _i x. ( 2 x. Z ) ) ) ) $.
    $( The vertices ` P ` , ` Q ` , ` R ` of the Morley triangle satisfy the
       linear relation ` ( ( P + ( J x. Q ) ) + ( ( J ^ 2 ) x. R ) ) = 0 ` ,
       where ` J ` is the product of the rotation coefficients for twice the
       trisected angles.  The hypotheses are those of ~ morleyConnes .  The
       relation follows from ~ morlemlinalg , applied to the rotations of
       ~ morlemfix3 and ~ morlemid , with ` J ` given by ~ morlemj .
       (Contributed by JAG, 13-Oct-2026.) $)
    morlemlin $p |- ( ph -> ( ( P + ( J x. Q ) ) + ( ( J ^ 2 ) x. R ) )
        = 0 ) $=
      ( ci c2 cmul co ce cfv cc wcel ax-icn a1i 2cn cmin cdiv wceq cc0 cpi cioo
      c3 cr elioore syl recnd 3cn wne 3ne0 divcld eqeltrd efcld caddc ang180pos
      mulcld simp1d simp2d efne0d cbru cexp morlemj simp3d 3re redivcld clt wbr
      c1 wa eliooord simpld 3pos divgt0d breqtrrd addassd addcld addcomd eqcomd
      oveq12d divdird oveq1d 3eqtrd morlemdne0 morlemfix3 morlemid morlemlinalg
      eqtrd 0cnd ) ADEFVBVCMVDVEZVDVEZVFVGZGHIVBVCLVDVEZVDVEZVFVGZVBVCNVDVEZVDV
      EZVFVGZKSTUAUBUCUDAYIAVBYHVBVHVIAVJVKZAVCLVCVHVIAVLVKZALEDVMVEFDVMVEJVEZV
      SVNVEZVHLYQVOAPVKZAYPVSAYPAYPVPVQVRVEZVIZYPVTVIUNYPVPVQWAWBZWCZVSVHVIAWDV
      KZVSVPWEAWFVKZWGWHZWLWLZWIAYFAVBYEYNAVCMYOAMFEVMVEDEVMVEJVEZVSVNVEZVHMUUH
      VOAQVKZAUUGVSAUUGAUUGYSVIZUUGVTVIAUUJDFVMVEEFVMVEJVEZYSVIZUUGUUKWJVEZYPWJ
      VEZVQVOZABCDEFJOSTUAUEUFUGUNWKZWMZUUGVPVQWAWBZWCZUUCUUDWGWHZWLWLZWIAYLAVB
      YKYNAVCNYOANUUKVSVNVEZVHNUVBVOARVKZAUUKVSAUUKAUULUUKVTVIAUUJUULUUOUUPWNZU
      UKVPVQWAWBZWCZUUCUUDWGWHZWLWLZWIAYIUUFWOAYFUVAWOAYLUVHWOKYJYGVDVEYMVDVEVO
      AVAVKAKVSWPVGVOZKVSWQVEXDVOZKXDWEZABCDEFJKLMNOPQRSTUAUEUFUGUNVAWRZWNAUVIU
      VJUVKUVLWSAMNLAMUUHVTUUIAUUGVSUURVSVTVIAWTVKZUUDXAWHZANUVBVTUVCAUUKVSUVEU
      VMUUDXAWHZALYQVTYRAYPVSUUAUVMUUDXAWHZAVPUUHMXBAUUGVSUURUVMAVPUUGXBXCZUUGV
      QXBXCZAUUJUVQUVRXEUUQUUGVPVQXFWBXGVPVSXBXCAXHVKZXIUUIXJZAVPUVBNXBAUUKVSUV
      EUVMAVPUUKXBXCZUUKVQXBXCZAUULUWAUWBXEUVDUUKVPVQXFWBXGUVSXIUVCXJZAVPYQLXBA
      YPVSUUAUVMAVPYPXBXCZYPVQXBXCZAYTUWDUWEXEUNYPVPVQXFWBXGUVSXIYRXJZAMNWJVEZL
      WJVEZLMWJVEZNWJVEZVQVSVNVEZAUWJUWHAUWJLUWGWJVEUWHALMNUUEUUTUVGXKALUWGUUEA
      MNUUTUVGXLXMYCXNAUWJYQUUHWJVEZUVBWJVEZYPUUGWJVEZUUKWJVEZVSVNVEZUWKAUWIUWL
      NUVBWJALYQMUUHWJYRUUIXOUVCXOAUWPUWMAUWPUWNVSVNVEZUVBWJVEUWMAUWNUUKVSAYPUU
      GUUBUUSXLUVFUUCUUDXPAUWQUWLUVBWJAYPUUGVSUUBUUSUUCUUDXPXQYCXNAUWOVQVSVNAUW
      OYPUUMWJVEUUNVQAYPUUGUUKUUBUUSUVFXKAYPUUMUUBAUUGUUKUUSUVFXLXMAUUJUULUUOUU
      PWSXRXQXRZYCXSANLMUVOUVPUVNUWCUWFUVTANLWJVEMWJVEZUWJUWKAUWSNUWIWJVEUWJANL
      MUVGUUEUUTXKANUWIUVGALMUUEUUTXLXMYCUWRYCXSALMNUVPUVNUVOUWFUVTUWCUWRXSADYJ
      EYGIEVMVEVDVEWJVEDVMVEVDVEWJVEIVOZEYGFYMGFVMVEVDVEWJVEEVMVEVDVEWJVEGVOZFY
      MDYJHDVMVEVDVEWJVEFVMVEVDVEWJVEHVOZABCDEFGHIJLMNOSTUAUBUCUDUEUFUGUHUIUJUK
      ULUMUOUPUQURUSUTXTZWMAUWTUXAUXBUXCWNAUWTUXAUXBUXCWSABCDEFJVPLMNOPQRSTUAAY
      DUEUFUGYAYB $.
  $}

  ${
    morlemeqrot.u $e |- ( ph -> U e. CC ) $.
    morlemeqrot.v $e |- ( ph -> V e. CC ) $.
    morlemeqrot.w $e |- ( ph -> W e. CC ) $.
    morlemeqrot.j $e |- ( ph -> J e. CC ) $.
    morlemeqrot.1 $e |- ( ph -> ( J ^ 3 ) = 1 ) $.
    morlemeqrot.2 $e |- ( ph -> ( ( U + ( J x. V ) ) + ( ( J ^ 2 ) x. W ) )
        = 0 ) $.
    $( For a cube root of unity ` J ` , the relation
       ` ( ( U + ( J x. V ) ) + ( ( J ^ 2 ) x. W ) ) = 0 ` is preserved when
       ` U ` , ` V ` , ` W ` are replaced by ` W ` , ` U ` , ` V ` .
       (Contributed by JAG, 13-Oct-2026.) $)
    morlemeqrot $p |- ( ph -> ( ( W + ( J x. U ) ) + ( ( J ^ 2 ) x. V ) )
        = 0 ) $=
      ( cmul co c2 cexp caddc cc0 mulcld eqtrd c1 add32d addcomd oveq1d mulassd
      sqcld addcld adddid sqvald eqcomd oveq2d c3 mulcomd wceq 2p1e3 oveq2i a1i
      cn0 wcel 2nn0 expp1d eqtr3d eqtr4d mullidd oveq12d mul01d ) ACBLMZCNOMZDL
      MZPMZEPMZEVFPMZVHPMZQAVJVFEPMZVHPMVLAVFVHEACBIFRZAVGDACIUEZGRHUAAVMVKVHPA
      VFEVNHUBUCSACBCDLMZPMZVGELMZPMZLMZVJQAVTCVQLMZCVRLMZPMVJACVQVRIABVPFACDIG
      RZUFAVGEVOHRUGAWAVIWBEPAWAVFCVPLMZPMVIACBVPIFWCUGAWDVHVFPAVHWDAVHCCLMZDLM
      WDAVGWEDLACIUHUCACCDIIGUDSUIUJSACVGLMZELMZWBEACVGEIVOHUDAWGTELMEAWFTELAWF
      CUKOMZTAWFVGCLMZWHACVGIVOULACNTPMZOMZWHWIWKWHUMAWJUKCOUNUOUPACNINUQURAUSU
      PUTVAVBJSUCAEHVCSVAVDSAVTCQLMQAVSQCLKUJACIVESVAVA $.
  $}

  ${
    morlemeqd.u $e |- ( ph -> U e. CC ) $.
    morlemeqd.v $e |- ( ph -> V e. CC ) $.
    morlemeqd.w $e |- ( ph -> W e. CC ) $.
    morlemeqd.j $e |- ( ph -> J = ( bRoU ` 3 ) ) $.
    morlemeqd.3 $e |- ( ph -> ( ( U + ( J x. V ) ) + ( ( J ^ 2 ) x. W ) )
        = 0 ) $.
    $( If ` ( ( U + ( J x. V ) ) + ( ( J ^ 2 ) x. W ) ) = 0 ` , where ` J ` is
       the basic cube root of unity ` ( bRoU `` 3 ) ` , then the side
       ` ( V - W ) ` of the triangle with vertices ` U ` , ` V ` , ` W ` is
       ` J ` times its side ` ( U - V ) ` .  (Contributed by JAG,
       13-Oct-2026.) $)
    morlemeqd $p |- ( ph -> ( V - W ) = ( J x. ( U - V ) ) ) $=
      ( cmin co cmul wceq caddc c3 cexp cc0 c1 eqtrd cbru cfv cc wcel 3nn brucn
      cn ax-mp a1i eqeltrd subdid oveq2d mulcld addsubassd addcld sqcld addcomd
      c2 oveq1d bruvalexp morlemeqrot 1cnd adddird mullidd oveq12d addassd eqid
      eqtr3d bru3eq mul02d eqtr4d addcand mpbid pncan2d subcld subaddd mpbird )
      ADEKLCBDKLZMLZNEVSOLZDNAVTECBMLZCDMLZKLZOLZDAVSWCEOACBDACPUAUBZUCIWEUCUDZ
      APUGUDZWFUEPUFUHUIUJZFGUKULAEWAOLZWBKLZWDDAEWAWBHACBWHFUMZACDWHGUMZUNAWJW
      BDOLZWBKLDAWIWMWBKACURQLZDMLZWIOLZWOWMOLZNWIWMNAWPRWQAWIWOOLWPRAWIWOAEWAH
      WKUOZAWNDACWHUPZGUMZUQABCDEFGHWHACPQLWEPQLZSACWEPQIUSXASNZAWGXBUEPUTUHUIT
      JVAVHAWNCOLZSOLZDMLZWQRAXEWOWBOLZDOLZWQAXEXCDMLZSDMLZOLXGAXCSDAWNCWSWHUOA
      VBGVCAXHXFXIDOAWNCDWSWHGVCADGVDVETAWOWBDWTWLGVFTAXERDMLRAXDRDMAXDWEURQLZW
      EOLZSOLZRAXCXKSOAWNXJCWEOACWEURQIUSIVEUSXLRNAWEWEVGVIUITUSADGVJTVHVKAWOWI
      WMWTWRAWBDWLGUOVLVMUSAWBDWLGVNTVHTADEVSGHACVRWHABDFGVOUMVPVQ $.
  $}

  ${
    morlemeqi.u $e |- ( ph -> U e. CC ) $.
    morlemeqi.v $e |- ( ph -> V e. CC ) $.
    morlemeqi.w $e |- ( ph -> W e. CC ) $.
    morlemeqi.j $e |- ( ph -> J = ( bRoU ` 3 ) ) $.
    morlemeqi.3 $e |- ( ph -> ( ( U + ( J x. V ) ) + ( ( J ^ 2 ) x. W ) )
        = 0 ) $.
    $( Three complex numbers ` U ` , ` V ` , ` W ` with
       ` ( ( U + ( J x. V ) ) + ( ( J ^ 2 ) x. W ) ) = 0 ` , for ` J ` the
       basic cube root of unity ` ( bRoU `` 3 ) ` , form an equilateral
       triangle: all three sides have the length of ` ( U - V ) ` .
       (Contributed by JAG, 13-Oct-2026.) $)
    morlemeqi $p |- ( ph
        -> ( ( abs ` ( W - U ) ) = ( abs ` ( U - V ) ) /\ ( abs ` ( V - W ) )
        = ( abs ` ( U - V ) ) ) ) $=
      ( co cabs cfv wceq c1 cmul c3 ci c2 cpi cmin cbru cc wcel 3nn brucn ax-mp
      cn a1i eqeltrd oveq1d bruvalexp eqtrd morlemeqrot morlemeqd fveq2d subcld
      cexp absmuld cdiv ce bruval ax-icn mulcomi oveq2i 2cn mul12i eqtri oveq1i
      picn mulcli 3cn 3ne0 divassi fveq2i 2re pire 3re redivcli remulcli absefi
      cr 3eqtrd abscld recnd mullidd eqcomd jca ) AEBUAKZLMZBDUAKZLMZNDEUAKZLMZ
      WLNAWLWJAWLOWJPKZWJAWLCWIPKZLMCLMZWJPKWOAWKWPLAECBDHFGIABCDEFGHACQUBMZUCI
      WRUCUDZAQUHUDZWSUEQUFUGUIUJZACQURKWRQURKZOACWRQURIUKXBONZAWTXCUEQULUGUIUM
      JUNUOUPACWIXAAEBHFUQZUSAWQOWJPAWQRSTQUTKZPKZPKZVAMZLMZOACXHLACWRXHIWRXHNA
      WRSTRPKZPKZQUTKZVAMZXHWTWRXMNUEQVBUGXLXGVAXLRSTPKZQUTKZPKZXGXLRXNPKZQUTKX
      PXKXQQUTXKSRTPKZPKXQXJXRSPTRVJVCVDVESRTVFVCVJVGVHVIRXNQVCSTVFVJVKVLVMVNVH
      XOXFRPSTQVFVJVLVMVNVEVHVOVHUIUMUPXIONZAXFWBUDXSSXEVPTQVQVRVMVSVTXFWAUGUIU
      MZUKWCAWJAWJAWIXDWDWEWFUMWGAWNOWLPKZWLAWNCWKPKZLMWQWLPKYAAWMYBLABCDEFGHIJ
      UOUPACWKXAABDFGUQZUSAWQOWLPXTUKWCAWLAWLAWKYCWDWEWFUMWH $.
  $}

  ${
    $d A x y $.  $d B x y $.  $d C x y $.  $d P x y $.  $d Q x y $.
    $d R x y $.
    morleyConnes.f $e |- F
        = ( x e. ( CC \ { 0 } ) , y e. ( CC \ { 0 } )
        |-> ( Im ` ( log ` ( y / x ) ) ) ) $.
    morleyConnes.x $e |- X = ( ( ( B - A ) F ( C - A ) ) / 3 ) $.
    morleyConnes.y $e |- Y = ( ( ( C - B ) F ( A - B ) ) / 3 ) $.
    morleyConnes.z $e |- Z = ( ( ( A - C ) F ( B - C ) ) / 3 ) $.
    morleyConnes.a $e |- ( ph -> A e. CC ) $.
    morleyConnes.b $e |- ( ph -> B e. CC ) $.
    morleyConnes.c $e |- ( ph -> C e. CC ) $.
    morleyConnes.p $e |- ( ph -> P e. CC ) $.
    morleyConnes.q $e |- ( ph -> Q e. CC ) $.
    morleyConnes.r $e |- ( ph -> R e. CC ) $.
    morleyConnes.ab $e |- ( ph -> A =/= B ) $.
    morleyConnes.bc $e |- ( ph -> B =/= C ) $.
    morleyConnes.ca $e |- ( ph -> C =/= A ) $.
    morleyConnes.ra $e |- ( ph -> R =/= A ) $.
    morleyConnes.rb $e |- ( ph -> R =/= B ) $.
    morleyConnes.pb $e |- ( ph -> P =/= B ) $.
    morleyConnes.pc $e |- ( ph -> P =/= C ) $.
    morleyConnes.qc $e |- ( ph -> Q =/= C ) $.
    morleyConnes.qa $e |- ( ph -> Q =/= A ) $.
    morleyConnes.o $e |- ( ph
      -> ( ( B - A ) F ( C - A ) ) e. ( 0 (,) _pi ) ) $.
    morleyConnes.1 $e |- ( ph -> ( ( B - A ) F ( R - A ) ) = X ) $.
    morleyConnes.2 $e |- ( ph -> ( ( Q - A ) F ( C - A ) ) = X ) $.
    morleyConnes.3 $e |- ( ph -> ( ( C - B ) F ( P - B ) ) = Y ) $.
    morleyConnes.4 $e |- ( ph -> ( ( R - B ) F ( A - B ) ) = Y ) $.
    morleyConnes.5 $e |- ( ph -> ( ( A - C ) F ( Q - C ) ) = Z ) $.
    morleyConnes.6 $e |- ( ph -> ( ( P - C ) F ( B - C ) ) = Z ) $.
    $( Morley's trisector theorem in the complex plane: the three points where
       adjacent angle trisectors of a triangle meet form an equilateral
       triangle.  The triangle has distinct vertices ` A ` , ` B ` , ` C ` and
       is positively oriented; ` F ` is the signed angle function, as in
       ~ ang2exp , and ` X ` , ` Y ` , ` Z ` are one third of the angles at
       ` A ` , ` B ` , ` C ` .  The point ` R ` is where the trisectors from
       ` A ` and ` B ` next to the side from ` A ` to ` B ` meet; likewise
       ` P ` for ` B ` and ` C ` , and ` Q ` for ` C ` and ` A ` .  The proof
       follows Connes: the composite rotations about consecutive vertices fix
       ` R ` , ` P ` and ` Q ` ( ~ morlemfix3 ), the rotations by twice the
       angles compose to the identity ( ~ morlemid ), which forces the linear
       relation of ~ morlemlin , and that relation says the triangle with
       vertices ` P ` , ` Q ` , ` R ` is equilateral ( ~ morlemeqi ).
       (Contributed by JAG, 13-Oct-2026.) $)
    morleyConnes $p |- ( ph
        -> ( ( abs ` ( R - P ) ) = ( abs ` ( P - Q ) ) /\ ( abs ` ( Q - R ) )
        = ( abs ` ( P - Q ) ) ) ) $=
      ( ci c2 cmul co ce cfv c3 cbru wceq cexp c1 eqid morlemj simp1d morlemlin
      wne morlemeqi ) AGUTVAKVBVCVBVCVDVEUTVALVBVCVBVCVDVEVBVCUTVAMVBVCVBVCVDVE
      VBVCZHIUAUBUCAVQVFVGVEVHVQVFVIVCVJVHVQVJVOABCDEFJVQKLMNOPQRSTUDUEUFUMVQVK
      ZVLVMABCDEFGHIJVQKLMNOPQRSTUAUBUCUDUEUFUGUHUIUJUKULUMUNUOUPUQURUSVRVNVP
      $.
  $}

$( (End of Jorge Agra's mathbox.) $)
