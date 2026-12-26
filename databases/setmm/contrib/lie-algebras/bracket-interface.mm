$[ set-full.mm $]

$( Lie algebras: definition and defining laws.

   Milestone "bracket-interface" of the MMXed mission "Lie algebras".
   Mission and definitions by mmxed.  Published from MMXed, https://mmxed.com .

   Licence: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/ .  When you share this work or
   something adapted from it, keep the "Contributed by" tags, say that it comes
   from MMXed with a link to https://mmxed.com , link to the licence, and say
   whether you changed it.
$)

$( Typesetting for the new symbol of this file. $)
$( $t
htmldef "LieAlg" as "LieAlg";
  althtmldef "LieAlg" as "LieAlg";
  latexdef "LieAlg" as "\mathrm{LieAlg}";
$)

$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Definition of Lie algebras
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  $c LieAlg $.

  $( Extend class notation with the class of Lie algebras. $)
  clie $a class LieAlg $.

  ${
    $d w r x y z $.
    $( Define the class of Lie algebras over a commutative ring of scalars:
       left modules with a bilinear, alternating bracket that satisfies the
       Jacobi identity.  The bracket is held in the ` .r ` slot, but it is not
       a ring multiplication: neither associativity nor a unit is assumed.  See
       Bourbaki, _Lie Groups and Lie Algebras_, Ch. I, Section 1, no. 2,
       Definition 1, p. 3; the scalar ring is introduced at the opening of
       Ch. I, p. 1.  (Contributed by mmxed, 20-Nov-2026.) $)
    df-lie $a |- LieAlg = { w e. LMod | ( ( Scalar ` w ) e. CRing /\ (
      A. x e. ( Base ` w ) A. y e. ( Base ` w ) ( x ( .r ` w ) y ) e.
      ( Base ` w ) /\ ( A. x e. ( Base ` w ) A. y e. ( Base ` w )
      A. z e. ( Base ` w ) ( ( x ( +g ` w ) y ) ( .r ` w ) z ) = ( ( x
      ( .r ` w ) z ) ( +g ` w ) ( y ( .r ` w ) z ) ) /\ ( A. x e. ( Base ` w )
      A. y e. ( Base ` w ) A. z e. ( Base ` w ) ( x ( .r ` w ) ( y ( +g ` w ) z
      ) ) = ( ( x ( .r ` w ) y ) ( +g ` w ) ( x ( .r ` w ) z ) ) /\ ( A. r e. (
      Base ` ( Scalar ` w ) ) A. x e. ( Base ` w ) A. y e. ( Base ` w ) ( ( r
      ( .s ` w ) x ) ( .r ` w ) y ) = ( r ( .s ` w ) ( x ( .r ` w ) y ) ) /\ (
      A. r e. ( Base ` ( Scalar ` w ) ) A. x e. ( Base ` w )
      A. y e. ( Base ` w ) ( x ( .r ` w ) ( r ( .s ` w ) y ) ) = ( r ( .s ` w )
      ( x ( .r ` w ) y ) ) /\ ( A. x e. ( Base ` w ) ( x ( .r ` w ) x ) =
      ( 0g ` w ) /\ A. x e. ( Base ` w ) A. y e. ( Base ` w )
      A. z e. ( Base ` w ) ( ( ( x ( .r ` w ) ( y ( .r ` w ) z ) ) ( +g ` w ) (
      y ( .r ` w ) ( z ( .r ` w ) x ) ) ) ( +g ` w ) ( z ( .r ` w ) ( x
      ( .r ` w ) y ) ) ) = ( 0g ` w ) ) ) ) ) ) ) ) } $.
  $}

  ${
    $d w r x y z $.  $d a b c s v $.  $d w a b c s v $.  $d r a b c s v $.
    $d x a b c s v $.  $d y a b c s v $.  $d z a b c s v $.
    $( Justified restatement of ~ df-lie .  The second hypothesis of the final
       ~ a1ii step is the definiens with every bound variable renamed, which
       shows that the definition does not depend on the choice of its bound
       variables.  (Contributed by mmxed, 26-Dec-2026.) $)
    dflie $p |- LieAlg = { w e. LMod | ( ( Scalar ` w ) e. CRing /\ (
      A. x e. ( Base ` w ) A. y e. ( Base ` w ) ( x ( .r ` w ) y ) e.
      ( Base ` w ) /\ ( A. x e. ( Base ` w ) A. y e. ( Base ` w )
      A. z e. ( Base ` w ) ( ( x ( +g ` w ) y ) ( .r ` w ) z ) = ( ( x
      ( .r ` w ) z ) ( +g ` w ) ( y ( .r ` w ) z ) ) /\ ( A. x e. ( Base ` w )
      A. y e. ( Base ` w ) A. z e. ( Base ` w ) ( x ( .r ` w ) ( y ( +g ` w ) z
      ) ) = ( ( x ( .r ` w ) y ) ( +g ` w ) ( x ( .r ` w ) z ) ) /\ ( A. r e. (
      Base ` ( Scalar ` w ) ) A. x e. ( Base ` w ) A. y e. ( Base ` w ) ( ( r
      ( .s ` w ) x ) ( .r ` w ) y ) = ( r ( .s ` w ) ( x ( .r ` w ) y ) ) /\ (
      A. r e. ( Base ` ( Scalar ` w ) ) A. x e. ( Base ` w )
      A. y e. ( Base ` w ) ( x ( .r ` w ) ( r ( .s ` w ) y ) ) = ( r ( .s ` w )
      ( x ( .r ` w ) y ) ) /\ ( A. x e. ( Base ` w ) ( x ( .r ` w ) x ) =
      ( 0g ` w ) /\ A. x e. ( Base ` w ) A. y e. ( Base ` w )
      A. z e. ( Base ` w ) ( ( ( x ( .r ` w ) ( y ( .r ` w ) z ) ) ( +g ` w ) (
      y ( .r ` w ) ( z ( .r ` w ) x ) ) ) ( +g ` w ) ( z ( .r ` w ) ( x
      ( .r ` w ) y ) ) ) = ( 0g ` w ) ) ) ) ) ) ) ) } $=
      ( clie cv csca cfv ccrg wcel cmulr co cbs wral cplusg wceq cvsca c0g wa
      clmod crab vv va vb vc vs df-lie id fveq2d eleq1d eqidd oveq123d eleq12d
      raleqbidv eqeq12d anbi12d oveq1d oveq2d cbvral2vw oveq12d cbvral3vw
      eqeq1d cbvralvw anbi12i anbi2i bitrdi cbvrabv a1ii )
      FDGZHIZJKZAGZBGZVJLIZMZVJNIZKZBVQOAVQOZVMVNVJPIZMZCGZVOMZVMWBVOMZVNWBVOMZ
      VTMZQZCVQOBVQOAVQOZVMVNWBVTMZVOMZVPWDVTMZQZCVQOBVQOAVQOZEGZVMVJRIZMZVNVOM
      ZWNVPWOMZQZBVQOAVQOEVKNIZOZVMWNVNWOMZVOMZWRQZBVQOAVQOEWTOZVMVMVOMZVJSIZQZ
      AVQOZVMWEVOMZVNWBVMVOMZVOMZVTMZWBVPVOMZVTMZXGQZCVQOBVQOAVQOZTZTZTZTZTZTZT
      ZDUAUBZQUCGZHIZJKZUDGZUEGZYFLIZMZYFNIZKZUEYMOZUDYMOZYIYJYFPIZMZUFGZYKMZYI
      YSYKMZYJYSYKMZYQMZQZUFYMOZUEYMOZUDYMOZYIYJYSYQMZYKMZYLUUAYQMZQZUFYMOZUEYM
      OZUDYMOZUGGZYIYFRIZMZYJYKMZUUOYLUUPMZQZUEYMOZUDYMOZUGYGNIZOZYIUUOYJUUPMZY
      KMZUUSQZUEYMOZUDYMOZUGUVCOZYIYIYKMZYFSIZQZUDYMOZYIUUBYKMZYJYSYIYKMZYKMZYQ
      MZYSYLYKMZYQMZUVLQZUFYMOZUEYMOZUDYMOZTZTZTZTZTZTZTZUCUAUBYEQABCDEUHUWKYDU
      CDUAYFVJQZUWKVLYIYJVOMZVQKZUEVQOZUDVQOZYIYJVTMZYSVOMZYIYSVOMZYJYSVOMZVTMZ
      QZUFVQOZUEVQOZUDVQOZYIYJYSVTMZVOMZUWMUWSVTMZQZUFVQOZUEVQOZUDVQOZUUOYIWOMZ
      YJVOMZUUOUWMWOMZQZUEVQOZUDVQOZUGWTOZYIUUOYJWOMZVOMZUXOQZUEVQOZUDVQOZUGWTO
      ZYIYIVOMZXGQZUDVQOZYIUWTVOMZYJYSYIVOMZVOMZVTMZYSUWMVOMZVTMZXGQZUFVQOZUEVQ
      OZUDVQOZTZTZTZTZTZTZTYDUWLYHVLUWJVUDUWLYGVKJUWLYFVJHUWLUIZUJZUKUWLYPUWPUW
      IVUCUWLYOUWOUDYMVQUWLYFVJNVUEUJZUWLYNUWNUEYMVQVUGUWLYLUWMYMVQUWLYIYIYJYJY
      KVOUWLYFVJLVUEUJZUWLYIULZUWLYJULZUMZVUGUNUOUOUWLUUGUXEUWHVUBUWLUUFUXDUDYM
      VQVUGUWLUUEUXCUEYMVQVUGUWLUUDUXBUFYMVQVUGUWLYTUWRUUCUXAUWLYRUWQYSYSYKVOVU
      HUWLYIYIYJYJYQVTUWLYFVJPVUEUJZVUIVUJUMUWLYSULZUMUWLUUAUWSUUBUWTYQVTVULUWL
      YIYIYSYSYKVOVUHVUIVUMUMZUWLYJYJYSYSYKVOVUHVUJVUMUMZUMUPUOUOUOUWLUUNUXLUWG
      VUAUWLUUMUXKUDYMVQVUGUWLUULUXJUEYMVQVUGUWLUUKUXIUFYMVQVUGUWLUUIUXGUUJUXHU
      WLYIYIUUHUXFYKVOVUHVUIUWLYJYJYSYSYQVTVULVUJVUMUMUMUWLYLUWMUUAUWSYQVTVULVU
      KVUNUMUPUOUOUOUWLUVDUXSUWFUYTUWLUVBUXRUGUVCWTUWLYGVKNVUFUJZUWLUVAUXQUDYMV
      QVUGUWLUUTUXPUEYMVQVUGUWLUURUXNUUSUXOUWLUUQUXMYJYJYKVOVUHUWLUUOUUOYIYIUUP
      WOUWLYFVJRVUEUJZUWLUUOULZVUIUMVUJUMUWLUUOUUOYLUWMUUPWOVUQVURVUKUMZUPUOUOU
      OUWLUVJUYEUWEUYSUWLUVIUYDUGUVCWTVUPUWLUVHUYCUDYMVQVUGUWLUVGUYBUEYMVQVUGUW
      LUVFUYAUUSUXOUWLYIYIUVEUXTYKVOVUHVUIUWLUUOUUOYJYJUUPWOVUQVURVUJUMUMVUSUPU
      OUOUOUWLUVNUYHUWDUYRUWLUVMUYGUDYMVQVUGUWLUVKUYFUVLXGUWLYIYIYIYIYKVOVUHVUI
      VUIUMUWLYFVJSVUEUJZUPUOUWLUWCUYQUDYMVQVUGUWLUWBUYPUEYMVQVUGUWLUWAUYOUFYMV
      QVUGUWLUVTUYNUVLXGUWLUVRUYLUVSUYMYQVTVULUWLUVOUYIUVQUYKYQVTVULUWLYIYIUUBU
      WTYKVOVUHVUIVUOUMUWLYJYJUVPUYJYKVOVUHVUJUWLYSYSYIYIYKVOVUHVUMVUIUMUMUMUWL
      YSYSYLUWMYKVOVUHVUMVUKUMUMVUTUPUOUOUOUQUQUQUQUQUQUQVUDYCVLUWPVSVUCYBUWNVR
      VMYJVOMZVQKUDUEABVQVQYIVMQZUWMVVAVQVVBYIVMYJVOVVBUIZURZUKYJVNQZVVAVPVQVVE
      YJVNVMVOVVEUIZUSZUKUTUXEWHVUBYAUXBWGVMYJVTMZYSVOMZVMYSVOMZUWTVTMZQWAYSVOM
      ZVVJVNYSVOMZVTMZQUDUEUFABCVQVQVQVVBUWRVVIUXAVVKVVBUWQVVHYSVOVVBYIVMYJVTVV
      CURURVVBUWSVVJUWTVTVVBYIVMYSVOVVCURZURUPVVEVVIVVLVVKVVNVVEVVHWAYSVOVVEYJV
      NVMVTVVFUSURVVEUWTVVMVVJVTVVEYJVNYSVOVVFURZUSUPYSWBQZVVLWCVVNWFVVQYSWBWAV
      OVVQUIZUSVVQVVJWDVVMWEVTVVQYSWBVMVOVVRUSZVVQYSWBVNVOVVRUSZVAUPVBUXLWMVUAX
      TUXIWLVMUXFVOMZVVAVVJVTMZQVMVNYSVTMZVOMZVPVVJVTMZQUDUEUFABCVQVQVQVVBUXGVW
      AUXHVWBVVBYIVMUXFVOVVCURVVBUWMVVAUWSVVJVTVVDVVOVAUPVVEVWAVWDVWBVWEVVEUXFV
      WCVMVOVVEYJVNYSVTVVFURUSVVEVVAVPVVJVTVVGURUPVVQVWDWJVWEWKVVQVWCWIVMVOVVQY
      SWBVNVTVVRUSUSVVQVVJWDVPVTVVSUSUPVBUXSXAUYTXSUXPWSWNYIWOMZYJVOMZWNUWMWOMZ
      QWPYJVOMZWNVVAWOMZQUGUDUEEABWTVQVQUUOWNQZUXNVWGUXOVWHVWKUXMVWFYJVOVWKUUOW
      NYIWOVWKUIZURURVWKUUOWNUWMWOVWLURZUPVVBVWGVWIVWHVWJVVBVWFWPYJVOVVBYIVMWNW
      OVVCUSURVVBUWMVVAWNWOVVDUSZUPVVEVWIWQVWJWRVVEYJVNWPVOVVFUSVVEVVAVPWNWOVVG
      USZUPVBUYEXEUYSXRUYBXDYIWNYJWOMZVOMZVWHQVMVWPVOMZVWJQUGUDUEEABWTVQVQVWKUY
      AVWQUXOVWHVWKUXTVWPYIVOVWKUUOWNYJWOVWLURUSVWMUPVVBVWQVWRVWHVWJVVBYIVMVWPV
      OVVCURVWNUPVVEVWRXCVWJWRVVEVWPXBVMVOVVEYJVNWNWOVVFUSUSVWOUPVBUYHXIUYRXQUY
      GXHUDAVQVVBUYFXFXGVVBYIVMYIVMVOVVCVVCVAVCVDUYOXPVMUWTVOMZYJYSVMVOMZVOMZVT
      MZYSVVAVOMZVTMZXGQVMVVMVOMZVNVWTVOMZVTMZYSVPVOMZVTMZXGQUDUEUFABCVQVQVQVVB
      UYNVXDXGVVBUYLVXBUYMVXCVTVVBUYIVWSUYKVXAVTVVBYIVMUWTVOVVCURVVBUYJVWTYJVOV
      VBYIVMYSVOVVCUSUSVAVVBUWMVVAYSVOVVDUSVAVCVVEVXDVXIXGVVEVXBVXGVXCVXHVTVVEV
      WSVXEVXAVXFVTVVEUWTVVMVMVOVVPUSVVEYJVNVWTVOVVFURVAVVEVVAVPYSVOVVGUSVAVCVV
      QVXIXOXGVVQVXGXMVXHXNVTVVQVXEXJVXFXLVTVVQVVMWEVMVOVVTUSVVQVWTXKVNVOVVQYSW
      BVMVOVVRURUSVAVVQYSWBVPVOVVRURVAVCVBVEVEVEVEVEVEVFVGVHVI $.
  $}

  ${
    $d w W $.  $d w V $.  $d w F $.  $d w B $.  $d w .+ $.  $d w .x. $.
    $d w .X. $.  $d w .0. $.  $d w r $.  $d w x $.  $d w y $.  $d w z $.
    $d r x y z $.  $d W r x y z $.  $d V r x y z $.  $d F r x y z $.
    $d B r x y z $.  $d .+ r x y z $.  $d .x. r x y z $.  $d .X. r x y z $.
    $d .0. r x y z $.
    islie.v $e |- V = ( Base ` W ) $.
    islie.f $e |- F = ( Scalar ` W ) $.
    islie.b $e |- B = ( Base ` F ) $.
    islie.a $e |- .+ = ( +g ` W ) $.
    islie.s $e |- .x. = ( .s ` W ) $.
    islie.t $e |- .X. = ( .r ` W ) $.
    islie.o $e |- .0. = ( 0g ` W ) $.
    $( Membership in the class of Lie algebras, expressed through the base,
       scalar and operation identifications.  See Bourbaki, _Lie Groups and Lie
       Algebras_, Ch. I, Section 1, no. 2, Definition 1, p. 3.  (Contributed by
       mmxed, 1-Dec-2026.) $)
    islie $p |- ( W e. LieAlg <-> ( W e. LMod /\ ( F e. CRing /\ ( A. x e. V
      A. y e. V ( x .X. y ) e. V /\ ( A. x e. V A. y e. V A. z e. V ( ( x .+ y
      ) .X. z ) = ( ( x .X. z ) .+ ( y .X. z ) ) /\ ( A. x e. V A. y e. V
      A. z e. V ( x .X. ( y .+ z ) ) = ( ( x .X. y ) .+ ( x .X. z ) ) /\ (
      A. r e. B A. x e. V A. y e. V ( ( r .x. x ) .X. y ) = ( r .x. ( x .X. y )
      ) /\ ( A. r e. B A. x e. V A. y e. V ( x .X. ( r .x. y ) ) = ( r .x. ( x
      .X. y ) ) /\ ( A. x e. V ( x .X. x ) = .0. /\ A. x e. V A. y e. V
      A. z e. V ( ( ( x .X. ( y .X. z ) ) .+ ( y .X. ( z .X. x ) ) ) .+ ( z .X.
      ( x .X. y ) ) ) = .0. ) ) ) ) ) ) ) ) ) $=
      ( vw cv csca cfv ccrg wcel cmulr co cbs wral cplusg wceq cvsca c0g wa
      clmod clie fveq2 eqtr4di eleq1d oveqd eleq12d raleqbidv eqidd oveq123d
      eqeq12d fveq2d anbi12d dflie elrab2 )
      TUAZUBUCZUDUEZAUAZBUAZVJUFUCZUGZVJUHUCZUEZBVQUIZAVQUIZVMVNVJUJUCZUGZCUAZV
      OUGZVMWCVOUGZVNWCVOUGZWAUGZUKZCVQUIZBVQUIZAVQUIZVMVNWCWAUGZVOUGZVPWEWAUGZ
      UKZCVQUIZBVQUIZAVQUIZLUAZVMVJULUCZUGZVNVOUGZWSVPWTUGZUKZBVQUIZAVQUIZLVKUH
      UCZUIZVMWSVNWTUGZVOUGZXCUKZBVQUIZAVQUIZLXGUIZVMVMVOUGZVJUMUCZUKZAVQUIZVMW
      FVOUGZVNWCVMVOUGZVOUGZWAUGZWCVPVOUGZWAUGZXPUKZCVQUIZBVQUIZAVQUIZUNZUNZUNZ
      UNZUNZUNZUNHUDUEZVMVNGUGZIUEZBIUIZAIUIZVMVNEUGZWCGUGZVMWCGUGZVNWCGUGZEUGZ
      UKZCIUIZBIUIZAIUIZVMVNWCEUGZGUGZYPUUBEUGZUKZCIUIZBIUIZAIUIZWSVMFUGZVNGUGZ
      WSYPFUGZUKZBIUIZAIUIZLDUIZVMWSVNFUGZGUGZUURUKZBIUIZAIUIZLDUIZVMVMGUGZKUKZ
      AIUIZVMUUCGUGZVNWCVMGUGZGUGZEUGZWCYPGUGZEUGZKUKZCIUIZBIUIZAIUIZUNZUNZUNZU
      NZUNZUNZUNTJUOUPVJJUKZVLYOYNUWGUWHVKHUDUWHVKJUBUCHVJJUBUQNURZUSUWHVTYSYMU
      WFUWHVSYRAVQIUWHVQJUHUCIVJJUHUQMURZUWHVRYQBVQIUWJUWHVPYPVQIUWHVOGVMVNUWHV
      OJUFUCGVJJUFUQRURZUTZUWJVAVBVBUWHWKUUHYLUWEUWHWJUUGAVQIUWJUWHWIUUFBVQIUWJ
      UWHWHUUECVQIUWJUWHWDUUAWGUUDUWHWBYTWCWCVOGUWKUWHWAEVMVNUWHWAJUJUCEVJJUJUQ
      PURZUTUWHWCVCZVDUWHWEUUBWFUUCWAEUWMUWHVOGVMWCUWKUTZUWHVOGVNWCUWKUTZVDVEVB
      VBVBUWHWRUUOYKUWDUWHWQUUNAVQIUWJUWHWPUUMBVQIUWJUWHWOUULCVQIUWJUWHWMUUJWNU
      UKUWHVMVMWLUUIVOGUWKUWHVMVCZUWHWAEVNWCUWMUTVDUWHVPYPWEUUBWAEUWMUWLUWOVDVE
      VBVBVBUWHXHUVBYJUWCUWHXFUVALXGDUWHXGHUHUCDUWHVKHUHUWIVFOURZUWHXEUUTAVQIUW
      JUWHXDUUSBVQIUWJUWHXBUUQXCUURUWHXAUUPVNVNVOGUWKUWHWTFWSVMUWHWTJULUCFVJJUL
      UQQURZUTUWHVNVCZVDUWHWSWSVPYPWTFUWSUWHWSVCUWLVDZVEVBVBVBUWHXNUVHYIUWBUWHX
      MUVGLXGDUWRUWHXLUVFAVQIUWJUWHXKUVEBVQIUWJUWHXJUVDXCUURUWHVMVMXIUVCVOGUWKU
      WQUWHWTFWSVNUWSUTVDUXAVEVBVBVBUWHXRUVKYHUWAUWHXQUVJAVQIUWJUWHXOUVIXPKUWHV
      OGVMVMUWKUTUWHXPJUMUCKVJJUMUQSURZVEVBUWHYGUVTAVQIUWJUWHYFUVSBVQIUWJUWHYEU
      VRCVQIUWJUWHYDUVQXPKUWHYBUVOYCUVPWAEUWMUWHXSUVLYAUVNWAEUWMUWHVMVMWFUUCVOG
      UWKUWQUWPVDUWHVNVNXTUVMVOGUWKUWTUWHVOGWCVMUWKUTVDVDUWHWCWCVPYPVOGUWKUWNUW
      LVDVDUXBVEVBVBVBVGVGVGVGVGVGVGABCTLVHVI $.
  $}

  ${
    $d r x y z $.  $d W r x y z $.  $d V r x y z $.  $d F r x y z $.
    $d B r x y z $.  $d .+ r x y z $.  $d .x. r x y z $.  $d .X. r x y z $.
    $d .0. r x y z $.  $d X r x y z $.  $d Y r x y z $.
    liecl.v $e |- V = ( Base ` W ) $.
    liecl.f $e |- F = ( Scalar ` W ) $.
    liecl.b $e |- B = ( Base ` F ) $.
    liecl.a $e |- .+ = ( +g ` W ) $.
    liecl.s $e |- .x. = ( .s ` W ) $.
    liecl.t $e |- .X. = ( .r ` W ) $.
    liecl.o $e |- .0. = ( 0g ` W ) $.
    $( Closure of the bracket of a Lie algebra.  (Contributed by mmxed,
       13-Dec-2026.) $)
    liecl $p |- ( ( W e. LieAlg /\ X e. V /\ Y e. V ) -> ( X .X. Y ) e. V ) $=
      ( clie wcel co wa vx cv vy wral vz wceq vr ccrg clmod islie biimpi simprd
      simpld eqidd id oveq123d eleq12d rspc2v syl5com imp 3impb )
      GRSZHFSZIFSZHIDTZFSZVCVDVEUAZVGVCUBUCZUDUCZDTZFSZUDFUEUBFUEZVHVGVCVMVIVJB
      TUFUCZDTVIVNDTZVJVNDTZBTUGUFFUEUDFUEUBFUEVIVJVNBTDTVKVOBTUGUFFUEUDFUEUBFU
      EUHUCZVICTVJDTVQVKCTZUGUDFUEUBFUEUHAUEVIVQVJCTDTVRUGUDFUEUBFUEUHAUEVIVIDT
      JUGUBFUEVIVPDTVJVNVIDTDTBTVNVKDTBTJUGUFFUEUDFUEUBFUEUAUAUAUAUAZVCEUISZVMV
      SUAZVCGUJSZVTWAUAZVCWBWCUAUBUDUFABCDEFGJUHKLMNOPQUKULUMUMUNVLVGHVJDTZFSUB
      UDHIFFVIHUGZVKWDFFWEVIHVJVJDDWEDUOWEUPWEVJUOUQWEFUOURVJIUGZWDVFFFWFHHVJID
      DWFDUOWFHUOWFUPUQWFFUOURUSUTVAVB $.
  $}

  ${
    $d r x y z $.  $d W r x y z $.  $d V r x y z $.  $d F r x y z $.
    $d B r x y z $.  $d .+ r x y z $.  $d .x. r x y z $.  $d .X. r x y z $.
    $d .0. r x y z $.  $d X r x y z $.  $d Y r x y z $.  $d Z r x y z $.
    liedirl.v $e |- V = ( Base ` W ) $.
    liedirl.f $e |- F = ( Scalar ` W ) $.
    liedirl.b $e |- B = ( Base ` F ) $.
    liedirl.a $e |- .+ = ( +g ` W ) $.
    liedirl.s $e |- .x. = ( .s ` W ) $.
    liedirl.t $e |- .X. = ( .r ` W ) $.
    liedirl.o $e |- .0. = ( 0g ` W ) $.
    $( The bracket of a Lie algebra is additive in its first argument.
       (Contributed by mmxed, 14-Dec-2026.) $)
    liedirl $p |- ( ( W e. LieAlg /\ ( X e. V /\ Y e. V /\ Z e. V ) ) -> ( ( X
      .+ Y ) .X. Z ) = ( ( X .X. Z ) .+ ( Y .X. Z ) ) ) $=
      ( clie wcel w3a co wceq vx cv vy vz wral vr wa ccrg clmod islie biimpi
      simprd simpld eqidd id oveq123d eqeq12d rspc3v syl5com imp )
      GSTZHFTIFTKFTUAZHIBUBZKDUBZHKDUBZIKDUBZBUBZUCZVDUDUEZUFUEZBUBZUGUEZDUBZVL
      VODUBZVMVODUBZBUBZUCZUGFUHUFFUHUDFUHZVEVKVDWAVLVMVOBUBDUBVLVMDUBZVQBUBUCU
      GFUHUFFUHUDFUHUIUEZVLCUBVMDUBWCWBCUBZUCUFFUHUDFUHUIAUHVLWCVMCUBDUBWDUCUFF
      UHUDFUHUIAUHVLVLDUBJUCUDFUHVLVRDUBVMVOVLDUBDUBBUBVOWBDUBBUBJUCUGFUHUFFUHU
      DFUHUJUJUJUJZVDWBFTUFFUHUDFUHZWAWEUJZVDEUKTZWFWGUJZVDGULTZWHWIUJZVDWJWKUJ
      UDUFUGABCDEFGJUILMNOPQRUMUNUOUOUOUPVTVKHVMBUBZVODUBZHVODUBZVRBUBZUCVFVODU
      BZWNIVODUBZBUBZUCUDUFUGHIKFFFVLHUCZVPWMVSWOWSVNWLVOVODDWSDUQZWSVLHVMVMBBW
      SBUQZWSURZWSVMUQUSWSVOUQZUSWSVQWNVRVRBBXAWSVLHVOVODDWTXBXCUSWSVRUQUSUTVMI
      UCZWMWPWOWRXDWLVFVOVODDXDDUQZXDHHVMIBBXDBUQZXDHUQXDURZUSXDVOUQZUSXDWNWNVR
      WQBBXFXDWNUQXDVMIVOVODDXEXGXHUSUSUTVOKUCZWPVGWRVJXIVFVFVOKDDXIDUQZXIVFUQX
      IURZUSXIWNVHWQVIBBXIBUQXIHHVOKDDXJXIHUQXKUSXIIIVOKDDXJXIIUQXKUSUSUTVAVBVC
      $.
  $}

  ${
    $d r x y z $.  $d W r x y z $.  $d V r x y z $.  $d F r x y z $.
    $d B r x y z $.  $d .+ r x y z $.  $d .x. r x y z $.  $d .X. r x y z $.
    $d .0. r x y z $.  $d X r x y z $.  $d Y r x y z $.  $d Z r x y z $.
    liedirr.v $e |- V = ( Base ` W ) $.
    liedirr.f $e |- F = ( Scalar ` W ) $.
    liedirr.b $e |- B = ( Base ` F ) $.
    liedirr.a $e |- .+ = ( +g ` W ) $.
    liedirr.s $e |- .x. = ( .s ` W ) $.
    liedirr.t $e |- .X. = ( .r ` W ) $.
    liedirr.o $e |- .0. = ( 0g ` W ) $.
    $( The bracket of a Lie algebra is additive in its second argument.
       (Contributed by mmxed, 14-Dec-2026.) $)
    liedirr $p |- ( ( W e. LieAlg /\ ( X e. V /\ Y e. V /\ Z e. V ) ) -> ( X
      .X. ( Y .+ Z ) ) = ( ( X .X. Y ) .+ ( X .X. Z ) ) ) $=
      ( clie wcel w3a co wceq vx cv vy vz wral vr wa ccrg clmod islie biimpi
      simprd simpld eqidd id oveq123d eqeq12d rspc3v syl5com imp )
      GSTZHFTIFTKFTUAZHIKBUBZDUBZHIDUBZHKDUBZBUBZUCZVDUDUEZUFUEZUGUEZBUBZDUBZVL
      VMDUBZVLVNDUBZBUBZUCZUGFUHUFFUHUDFUHZVEVKVDWAUIUEZVLCUBVMDUBWBVQCUBZUCUFF
      UHUDFUHUIAUHVLWBVMCUBDUBWCUCUFFUHUDFUHUIAUHVLVLDUBJUCUDFUHVLVMVNDUBZDUBVM
      VNVLDUBDUBBUBVNVQDUBBUBJUCUGFUHUFFUHUDFUHUJUJUJZVDVLVMBUBVNDUBVRWDBUBUCUG
      FUHUFFUHUDFUHZWAWEUJZVDVQFTUFFUHUDFUHZWFWGUJZVDEUKTZWHWIUJZVDGULTZWJWKUJZ
      VDWLWMUJUDUFUGABCDEFGJUILMNOPQRUMUNUOUOUOUOUPVTVKHVODUBZHVMDUBZHVNDUBZBUB
      ZUCHIVNBUBZDUBZVHWPBUBZUCUDUFUGHIKFFFVLHUCZVPWNVSWQXAVLHVOVODDXADUQZXAURZ
      XAVOUQUSXAVQWOVRWPBBXABUQXAVLHVMVMDDXBXCXAVMUQUSXAVLHVNVNDDXBXCXAVNUQUSUS
      UTVMIUCZWNWSWQWTXDHHVOWRDDXDDUQZXDHUQZXDVMIVNVNBBXDBUQZXDURZXDVNUQUSUSXDW
      OVHWPWPBBXGXDHHVMIDDXEXFXHUSXDWPUQUSUTVNKUCZWSVGWTVJXIHHWRVFDDXIDUQZXIHUQ
      ZXIIIVNKBBXIBUQZXIIUQXIURZUSUSXIVHVHWPVIBBXLXIVHUQXIHHVNKDDXJXKXMUSUSUTVA
      VBVC $.
  $}

  ${
    $d r x y z $.  $d W r x y z $.  $d V r x y z $.  $d F r x y z $.
    $d B r x y z $.  $d .+ r x y z $.  $d .x. r x y z $.  $d .X. r x y z $.
    $d .0. r x y z $.  $d A r x y z $.  $d X r x y z $.  $d Y r x y z $.
    lieass.v $e |- V = ( Base ` W ) $.
    lieass.f $e |- F = ( Scalar ` W ) $.
    lieass.b $e |- B = ( Base ` F ) $.
    lieass.a $e |- .+ = ( +g ` W ) $.
    lieass.s $e |- .x. = ( .s ` W ) $.
    lieass.t $e |- .X. = ( .r ` W ) $.
    lieass.o $e |- .0. = ( 0g ` W ) $.
    $( The bracket of a Lie algebra is compatible with scalar multiplication in
       its first argument.  (Contributed by mmxed, 14-Dec-2026.) $)
    lieass $p |- ( ( W e. LieAlg /\ ( A e. B /\ X e. V /\ Y e. V ) ) -> ( ( A
      .x. X ) .X. Y ) = ( A .x. ( X .X. Y ) ) ) $=
      ( clie wcel w3a co wceq vr cv vx vy wral vz wa ccrg clmod islie biimpi
      simprd simpld eqidd id oveq123d eqeq12d rspc3v syl5com imp )
      HSTZABTIGTJGTUAZAIDUBZJEUBZAIJEUBZDUBZUCZVDUDUEZUFUEZDUBZUGUEZEUBZVKVLVNE
      UBZDUBZUCZUGGUHUFGUHUDBUHZVEVJVDVSVLVKVNDUBEUBVQUCUGGUHUFGUHUDBUHVLVLEUBK
      UCUFGUHVLVNUIUEZEUBZEUBVNVTVLEUBEUBCUBVTVPEUBCUBKUCUIGUHUGGUHUFGUHUJUJZVD
      VLVNVTCUBEUBVPVLVTEUBZCUBUCUIGUHUGGUHUFGUHZVSWBUJZVDVLVNCUBVTEUBWCWACUBUC
      UIGUHUGGUHUFGUHZWDWEUJZVDVPGTUGGUHUFGUHZWFWGUJZVDFUKTZWHWIUJZVDHULTZWJWKU
      JZVDWLWMUJUFUGUIBCDEFGHKUDLMNOPQRUMUNUOUOUOUOUOUPVRVJAVLDUBZVNEUBZAVPDUBZ
      UCVFVNEUBZAIVNEUBZDUBZUCUDUFUGAIJBGGVKAUCZVOWOVQWPWTVMWNVNVNEEWTEUQWTVKAV
      LVLDDWTDUQZWTURZWTVLUQUSWTVNUQUSWTVKAVPVPDDXAXBWTVPUQUSUTVLIUCZWOWQWPWSXC
      WNVFVNVNEEXCEUQZXCAAVLIDDXCDUQZXCAUQZXCURZUSXCVNUQZUSXCAAVPWRDDXEXFXCVLIV
      NVNEEXDXGXHUSUSUTVNJUCZWQVGWSVIXIVFVFVNJEEXIEUQZXIVFUQXIURZUSXIAAWRVHDDXI
      DUQXIAUQXIIIVNJEEXJXIIUQXKUSUSUTVAVBVC $.
  $}

  ${
    $d r x y z $.  $d W r x y z $.  $d V r x y z $.  $d F r x y z $.
    $d B r x y z $.  $d .+ r x y z $.  $d .x. r x y z $.  $d .X. r x y z $.
    $d .0. r x y z $.  $d A r x y z $.  $d X r x y z $.  $d Y r x y z $.
    lieassr.v $e |- V = ( Base ` W ) $.
    lieassr.f $e |- F = ( Scalar ` W ) $.
    lieassr.b $e |- B = ( Base ` F ) $.
    lieassr.a $e |- .+ = ( +g ` W ) $.
    lieassr.s $e |- .x. = ( .s ` W ) $.
    lieassr.t $e |- .X. = ( .r ` W ) $.
    lieassr.o $e |- .0. = ( 0g ` W ) $.
    $( The bracket of a Lie algebra is compatible with scalar multiplication in
       its second argument.  (Contributed by mmxed, 14-Dec-2026.) $)
    lieassr $p |- ( ( W e. LieAlg /\ ( A e. B /\ X e. V /\ Y e. V ) ) -> ( X
      .X. ( A .x. Y ) ) = ( A .x. ( X .X. Y ) ) ) $=
      ( clie wcel w3a co wceq vx cv vr vy wral vz wa ccrg clmod islie biimpi
      simprd simpld eqidd id oveq123d eqeq12d rspc3v syl5com imp )
      HSTZABTIGTJGTUAZIAJDUBZEUBZAIJEUBZDUBZUCZVDUDUEZUFUEZUGUEZDUBZEUBZVLVKVME
      UBZDUBZUCZUGGUHUDGUHUFBUHZVEVJVDVSVKVKEUBKUCUDGUHVKVMUIUEZEUBZEUBVMVTVKEU
      BEUBCUBVTVPEUBCUBKUCUIGUHUGGUHUDGUHUJZVDVLVKDUBVMEUBVQUCUGGUHUDGUHUFBUHZV
      SWBUJZVDVKVMVTCUBEUBVPVKVTEUBZCUBUCUIGUHUGGUHUDGUHZWCWDUJZVDVKVMCUBVTEUBW
      EWACUBUCUIGUHUGGUHUDGUHZWFWGUJZVDVPGTUGGUHUDGUHZWHWIUJZVDFUKTZWJWKUJZVDHU
      LTZWLWMUJZVDWNWOUJUDUGUIBCDEFGHKUFLMNOPQRUMUNUOUOUOUOUOUOUPVRVJVKAVMDUBZE
      UBZAVPDUBZUCIWPEUBZAIVMEUBZDUBZUCUFUDUGAIJBGGVLAUCZVOWQVQWRXBVKVKVNWPEEXB
      EUQXBVKUQXBVLAVMVMDDXBDUQZXBURZXBVMUQUSUSXBVLAVPVPDDXCXDXBVPUQUSUTVKIUCZW
      QWSWRXAXEVKIWPWPEEXEEUQZXEURZXEWPUQUSXEAAVPWTDDXEDUQXEAUQXEVKIVMVMEEXFXGX
      EVMUQUSUSUTVMJUCZWSVGXAVIXHIIWPVFEEXHEUQZXHIUQZXHAAVMJDDXHDUQZXHAUQZXHURZ
      USUSXHAAWTVHDDXKXLXHIIVMJEEXIXJXMUSUSUTVAVBVC $.
  $}

  ${
    $d r x y z $.  $d W r x y z $.  $d V r x y z $.  $d F r x y z $.
    $d B r x y z $.  $d .+ r x y z $.  $d .x. r x y z $.  $d .X. r x y z $.
    $d .0. r x y z $.  $d X r x y z $.
    liealt.v $e |- V = ( Base ` W ) $.
    liealt.f $e |- F = ( Scalar ` W ) $.
    liealt.b $e |- B = ( Base ` F ) $.
    liealt.a $e |- .+ = ( +g ` W ) $.
    liealt.s $e |- .x. = ( .s ` W ) $.
    liealt.t $e |- .X. = ( .r ` W ) $.
    liealt.o $e |- .0. = ( 0g ` W ) $.
    $( The bracket of a Lie algebra is alternating: the bracket of an element
       with itself is zero.  Identity (1) of Bourbaki, _Lie Groups and Lie
       Algebras_, Ch. I, Section 1, no. 2, Definition 1, p. 3.  (Contributed by
       mmxed, 14-Dec-2026.) $)
    liealt $p |- ( ( W e. LieAlg /\ X e. V ) -> ( X .X. X ) = .0. ) $=
      ( clie wcel co wceq vx cv wral vy vz vr wa ccrg clmod islie biimpi simprd
      simpld eqidd id oveq123d eqeq12d rspcv syl5com imp )
      GQRZHFRZHHDSZITZVAUAUBZVEDSZITZUAFUCZVBVDVAVHVEUDUBZUEUBZDSZDSVIVJVEDSDSB
      SVJVEVIDSZDSBSITUEFUCUDFUCUAFUCZVAVEUFUBZVICSDSVNVLCSZTUDFUCUAFUCUFAUCZVH
      VMUGZVAVNVECSVIDSVOTUDFUCUAFUCUFAUCZVPVQUGZVAVEVIVJBSDSVLVEVJDSZBSTUEFUCU
      DFUCUAFUCZVRVSUGZVAVEVIBSVJDSVTVKBSTUEFUCUDFUCUAFUCZWAWBUGZVAVLFRUDFUCUAF
      UCZWCWDUGZVAEUHRZWEWFUGZVAGUIRZWGWHUGZVAWIWJUGUAUDUEABCDEFGIUFJKLMNOPUJUK
      ULULULULULULULUMVGVDUAHFVEHTZVFVCIIWKVEHVEHDDWKDUNWKUOZWLUPWKIUNUQURUSUT
      $.
  $}

  ${
    $d r x y z $.  $d W r x y z $.  $d V r x y z $.  $d F r x y z $.
    $d B r x y z $.  $d .+ r x y z $.  $d .x. r x y z $.  $d .X. r x y z $.
    $d .0. r x y z $.  $d X r x y z $.  $d Y r x y z $.  $d Z r x y z $.
    liejac.v $e |- V = ( Base ` W ) $.
    liejac.f $e |- F = ( Scalar ` W ) $.
    liejac.b $e |- B = ( Base ` F ) $.
    liejac.a $e |- .+ = ( +g ` W ) $.
    liejac.s $e |- .x. = ( .s ` W ) $.
    liejac.t $e |- .X. = ( .r ` W ) $.
    liejac.o $e |- .0. = ( 0g ` W ) $.
    $( The Jacobi identity for the bracket of a Lie algebra, in cyclic form.
       Identity (2) of Bourbaki, _Lie Groups and Lie Algebras_, Ch. I, Section
       1, no. 2, Definition 1, p. 3.  (Contributed by mmxed, 14-Dec-2026.) $)
    liejac $p |- ( ( W e. LieAlg /\ ( X e. V /\ Y e. V /\ Z e. V ) ) -> ( ( ( X
      .X. ( Y .X. Z ) ) .+ ( Y .X. ( Z .X. X ) ) ) .+ ( Z .X. ( X .X. Y ) ) ) =
      .0. ) $=
      ( clie wcel w3a co wceq vx cv vy vz wral vr wa ccrg clmod islie biimpi
      simprd eqidd id oveq123d eqeq12d rspc3v syl5com imp )
      GSTZHFTIFTKFTUAZHIKDUBZDUBZIKHDUBZDUBZBUBZKHIDUBZDUBZBUBZJUCZVCUDUEZUFUEZ
      UGUEZDUBZDUBZVOVPVNDUBZDUBZBUBZVPVNVODUBZDUBZBUBZJUCZUGFUHUFFUHUDFUHZVDVM
      VCVNVNDUBJUCUDFUHZWFVCVNUIUEZVOCUBDUBWHWBCUBZUCUFFUHUDFUHUIAUHZWGWFUJZVCW
      HVNCUBVODUBWIUCUFFUHUDFUHUIAUHZWJWKUJZVCVNVOVPBUBDUBWBVNVPDUBZBUBUCUGFUHU
      FFUHUDFUHZWLWMUJZVCVNVOBUBVPDUBWNVQBUBUCUGFUHUFFUHUDFUHZWOWPUJZVCWBFTUFFU
      HUDFUHZWQWRUJZVCEUKTZWSWTUJZVCGULTZXAXBUJZVCXCXDUJUDUFUGABCDEFGJUILMNOPQR
      UMUNUOUOUOUOUOUOUOUOWEVMHVQDUBZVOVPHDUBZDUBZBUBZVPHVODUBZDUBZBUBZJUCHIVPD
      UBZDUBZIXFDUBZBUBZVPVJDUBZBUBZJUCUDUFUGHIKFFFVNHUCZWDXKJJXRWAXHWCXJBBXRBU
      PZXRVRXEVTXGBBXSXRVNHVQVQDDXRDUPZXRUQZXRVQUPURXRVOVOVSXFDDXTXRVOUPZXRVPVP
      VNHDDXTXRVPUPZYAURURURXRVPVPWBXIDDXTYCXRVNHVOVODDXTYAYBURURURXRJUPUSVOIUC
      ZXKXQJJYDXHXOXJXPBBYDBUPZYDXEXMXGXNBBYEYDHHVQXLDDYDDUPZYDHUPZYDVOIVPVPDDY
      FYDUQZYDVPUPZURURYDVOIXFXFDDYFYHYDXFUPURURYDVPVPXIVJDDYFYIYDHHVOIDDYFYGYH
      URURURYDJUPUSVPKUCZXQVLJJYJXOVIXPVKBBYJBUPZYJXMVFXNVHBBYKYJHHXLVEDDYJDUPZ
      YJHUPZYJIIVPKDDYLYJIUPZYJUQZURURYJIIXFVGDDYLYNYJVPKHHDDYLYOYMURURURYJVPKV
      JVJDDYLYOYJVJUPURURYJJUPUSUTVAVB $.
  $}
