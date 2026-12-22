$[ set-main.mm $]
$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Mathbox for BTernaryTau
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  First-order logic
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)


$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Auxiliary axiom schemes
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    nfan1c.1 $e |- F/ x ph $.
    nfan1c.2 $e |- ( ph -> F/ x ps ) $.
    $( Variant of ~ nfan and commuted form of ~ nfan1 .  (Contributed by
       BTernaryTau, 31-Jul-2025.) $)
    nfan1c $p |- F/ x ( ps /\ ph ) $=
      ( wa wnf nfan1 ancom nfbii mpbi ) ABFZCGBAFZCGABCDEHLMCABIJK $.
  $}

  ${
    $d x y $.
    cbvex1v.1 $e |- F/ x ph $.
    cbvex1v.2 $e |- F/ y ph $.
    cbvex1v.3 $e |- ( ph -> F/ y ps ) $.
    cbvex1v.4 $e |- ( ph -> F/ x ch ) $.
    cbvex1v.5 $e |- ( ph -> ( x = y -> ( ps -> ch ) ) ) $.
    $( Rule used to change bound variables, using implicit substitution.
       (Contributed by BTernaryTau, 31-Jul-2025.) $)
    cbvex1v $p |- ( ph -> ( E. x ps -> E. y ch ) ) $=
      ( wn wal wex nfnd weq wi equcomi con3 syl56 df-ex cbv1v con3d 3imtr4g ) A
      BKZDLZKCKZELZKBDMCEMAUGUEAUFUDEDGFACDINABEHNEDODEOABCPUFUDPEDQJBCRSUAUBBD
      TCETUC $.
  $}

  ${
    $d x z $.  $d y z $.
    dvelimalcased.1 $e |- F/ x ph $.
    dvelimalcased.2 $e |- ( -. A. x x = y -> F/ z ph ) $.
    dvelimalcased.3 $e |- ( ( ph /\ -. A. x x = y ) -> F/ x ps ) $.
    dvelimalcased.4 $e |- ( ( ph /\ -. A. x x = y ) -> F/ z th ) $.
    dvelimalcased.5 $e |- ( ( ph /\ -. A. x x = y ) ->
        ( z = x -> ( ps -> th ) ) ) $.
    dvelimalcased.6 $e |- ( ( ph /\ A. x x = y ) -> ( ch -> th ) ) $.
    dvelimalcased.7 $e |- ( ph -> A. z ps ) $.
    dvelimalcased.8 $e |- ( ph -> A. x ch ) $.
    $( Eliminate a disjoint variable condition from a universally quantified
       statement using cases.  (Contributed by BTernaryTau, 31-Jul-2025.) $)
    dvelimalcased $p |- ( ph -> A. x th ) $=
      ( wal wi wa nfan ex weq nfa1 alimd mpid wn nfv nfan1c nfna1 cbv1v pm2.61d
      ) AEFUAZEPZDEPZAULCEPZUMOAULUNUMQAULRCDEAULEHUKEUBSMUCTUDAULUEZBGPZUMNAUO
      UPUMQAUORBDGEUOAGUOGUFIUGAUOEHUKEUHSJKLUITUDUJ $.
  $}

  ${
    $d x z $.  $d y z $.
    dvelimalcasei.1 $e |- ( -. A. x x = y -> F/ x ph ) $.
    dvelimalcasei.2 $e |- ( -. A. x x = y -> F/ z ch ) $.
    dvelimalcasei.3 $e |- ( -. A. x x = y -> ( z = x -> ( ph -> ch ) ) ) $.
    dvelimalcasei.4 $e |- ( A. x x = y -> ( ps -> ch ) ) $.
    dvelimalcasei.5 $e |- A. z ph $.
    dvelimalcasei.6 $e |- A. x ps $.
    $( Eliminate a disjoint variable condition from a universally quantified
       statement using cases.  Inference form of ~ dvelimalcased .  See
       ~ axsepg2 for an example of its use.  (Contributed by BTernaryTau,
       31-Jul-2025.) $)
    dvelimalcasei $p |- A. x ch $=
      ( wal wtru nftru weq wnf adantl wi a1i wn nfvd dvelimalcased mptru ) CDMN
      ABCDEFDODEPDMZUAZNFUBUFADQNGRUFCFQNHRUFFDPACSSNIRUEBCSNJRAFMNKTBDMNLTUCUD
      $.
  $}

  ${
    $d x z $.  $d y z $.
    dvelimexcased.1 $e |- F/ x ph $.
    dvelimexcased.2 $e |- ( -. A. x x = y -> F/ z ph ) $.
    dvelimexcased.3 $e |- ( ( ph /\ -. A. x x = y ) -> F/ x ps ) $.
    dvelimexcased.4 $e |- ( ( ph /\ -. A. x x = y ) -> F/ z th ) $.
    dvelimexcased.5 $e |- ( ( ph /\ -. A. x x = y ) ->
        ( z = x -> ( ps -> th ) ) ) $.
    dvelimexcased.6 $e |- ( ( ph /\ A. x x = y ) -> ( ch -> th ) ) $.
    dvelimexcased.7 $e |- ( ph -> E. z ps ) $.
    dvelimexcased.8 $e |- ( ph -> E. x ch ) $.
    $( Eliminate a disjoint variable condition from an existentially quantified
       statement using cases.  (Contributed by BTernaryTau, 31-Jul-2025.) $)
    dvelimexcased $p |- ( ph -> E. x th ) $=
      ( wex wi wa nfan ex weq wal nfa1 eximd mpid wn nfv nfan1c cbvex1v pm2.61d
      nfna1 ) AEFUAZEUBZDEPZAUMCEPZUNOAUMUOUNQAUMRCDEAUMEHULEUCSMUDTUEAUMUFZBGP
      ZUNNAUPUQUNQAUPRBDGEUPAGUPGUGIUHAUPEHULEUKSJKLUITUEUJ $.
  $}

  ${
    $d x z $.  $d y z $.
    dvelimexcasei.1 $e |- ( -. A. x x = y -> F/ x ph ) $.
    dvelimexcasei.2 $e |- ( -. A. x x = y -> F/ z ch ) $.
    dvelimexcasei.3 $e |- ( -. A. x x = y -> ( z = x -> ( ph -> ch ) ) ) $.
    dvelimexcasei.4 $e |- ( A. x x = y -> ( ps -> ch ) ) $.
    dvelimexcasei.5 $e |- E. z ph $.
    dvelimexcasei.6 $e |- E. x ps $.
    $( Eliminate a disjoint variable condition from an existentially quantified
       statement using cases.  Inference form of ~ dvelimexcased .  See
       ~ axnulg for an example of its use.  (Contributed by BTernaryTau,
       31-Jul-2025.) $)
    dvelimexcasei $p |- E. x ch $=
      ( wex wtru nftru weq wnf adantl wi a1i wal wn nfvd dvelimexcased mptru )
      CDMNABCDEFDODEPDUAZUBZNFUCUGADQNGRUGCFQNHRUGFDPACSSNIRUFBCSNJRAFMNKTBDMNL
      TUDUE $.
  $}

  ${
    $d ph y $.  $d ps x $.  $d x y $.
    eu8.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
    $( Uniqueness using implicit substitution.  (Contributed by BTernaryTau,
       8-Nov-2026.) $)
    eu8 $p |- ( E! x ph <-> E. x ( ph /\ A. y ( ps -> x = y ) ) ) $=
      ( weu weq wb wal wex wi wa cbveuvw bicomd equcoms eu6w dfbi2 albii equcom
      imbi2i equsalvw bicomi anbi12i ancom 19.26 3bitr4ri bitri exbii 3bitri )
      ACFBDFBDCGZHZDIZCJABCDGZKZDIZLZCJABCDEMBADCCBAHCDUMABENOZPULUPCULBUJKZUJB
      KZLZDIZUPUKUTDBUJQRUOALURDIZUSDIZLUPVAUOVBAVCUNURDUMUJBCDSTRVCABADCUQUAUB
      UCAUOUDURUSDUEUFUGUHUI $.
    $( $j usage 'eu8' avoids 'ax-8' 'ax-9' 'ax-10' 'ax-11' 'ax-12' 'ax-13'; $)
  $}


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  ZF set theory
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $d A x y $.
    reu6f.1 $e |- F/ y ph $.
    $( Version of ~ reu6 with disjoint variable condition replaced by
       nonfreeness hypothesis.  (Contributed by BTernaryTau, 29-Sep-2026.) $)
    reu6f $p |- ( E! x e. A ph <-> E. y e. A A. x e. A ( ph <-> x = y ) ) $=
      ( wreu cv wcel wa weu weq wb wral wrex df-reu wal wex wi biimprcd 3bitr4i
      19.28v eleq1w sbequ12 anbi12d equequ1 bibi12d equid simpl sylbir biimtrdi
      wsb tbt spimvw ibar bibi1d sps jca axc4i imim2i impd adantl adantr simplr
      biimp simpr biimpr syl6ci jcai ex impbid alimi impbii df-ral anbi2i exbii
      imp nfv nfan euf df-rex bitri ) ABDFBGDHZAIZBJZABCKZLZBDMZCDNZABDOWCWELZB
      PZCQCGDHZWGIZCQWDWHWJWLCWKWBWFRZIZBPZWKWMBPZIWJWLWKWMBUAWJWOWIWNBWJWKWMWI
      WKBCWEWIWKABCUKZIZCCKZLZWKWEWCWRWEWSWEWBWKAWQBCDUBZABCUCUDBCCUEUFWTWRWKWS
      WRCUGULWKWQUHUIUJUMWIWMBWBWFWIWBAWCWEWBAUNUOSUPUQURWNWIBWNWCWEWMWCWERWKWM
      WBAWEWFAWERWBAWEVDUSUTVAWNWEWCWNWEIZWBAWNWEWBWKWEWBRWMWEWBWKXASVBVPXBWBWF
      WEAWKWMWEVCWNWEVEAWEVFVGVHVIVJVKVLWGWPWKWFBDVMVNTVOWCBCWBACWBCVQEVRVSWGCD
      VTTWA $.
  $}

  ${
    $d A x y $.  $d A w y $.  $d A w z $.
    rmo6.1 $e |- F/ y ph $.
    $( Alternate version of ~ rmo2 where ` y ` has a restricted quantifier.
       The antecedent ` E. z z e. A ` on the right-hand side handles the case
       where ` A ` is empty.  (Contributed by BTernaryTau, 29-Sep-2026.) $)
    rmo6 $p |- ( E* x e. A ph <->
        ( E. z z e. A -> E. y e. A A. x e. A ( ph -> x = y ) ) ) $=
      ( vw cv wcel wex wi wral wrex wn wa df-rex sylbi ja eleq1w cbvexvw nfrexw
      wrmo weq wreu rmo5 nfcv nfn idd wal notbii alnex bitr4i pm2.21 expd alimi
      ralrid jctird eximd imbitrrdi reu6f biimp ralimi reximi a1d exsimpl con3i
      wb sylnbir sylibr nrexrmo syl rmo2i impbii bitri imbi1i ) ABEUBZCHEIZCJZA
      BCUCZKZBELZCEMZKZDHEIZDJZWBKVPWCVPABEMZABEUDZKWCABEUEWFWGWCWFNZVRVQWAOZCJ
      WBWHVQWICWFCACBECEUFFUAUGWHVQVQWAWHVQUHWHBHEIZAOZNZBUIZWAWHWKBJZNZWMWFWNA
      BEPUJZWKBUKULWMVTBEWLWJVTKBWLWJAVSWKVSUMUNUOUPQUQURWACEPUSWGWBVRWGAVSVGZB
      ELZCEMWBABCEFUTWRWACEWQVTBEAVSVAVBVCQVDRQVRWBVPVRNZWHVPWSWOWHVRWJBJZWOWJV
      QBCBCESTWNWTWJABVEVFVHWPVIABEVJVKABCEFVLRVMVRWEWBVRGHEIZGJWEVQXACGCGESTXA
      WDGDGDESTVNVOVN $.
  $}

  $( The intersection of the universal class with a class is itself.  A
     commuted form of ~ inv1 .  (Contributed by BTernaryTau, 24-Jun-2026.) $)
  inv2 $p |- ( _V i^i A ) = A $=
    ( cvv inv1 ineqcomi ) ABAACD $.

  ${
    jaeqifi.1 $e |- ( A = C -> ph ) $.
    jaeqifi.2 $e |- ( A = D -> ph ) $.
    jaeqifi.3 $e |- ( B = C -> ph ) $.
    jaeqifi.4 $e |- ( B = D -> ph ) $.
    $( Inference combining four equality antecedents into one equality of
       conditional operators antecedent.  (Contributed by BTernaryTau,
       14-Jul-2026.) $)
    jaeqifi $p |- ( if ( ps , A , B ) = if ( ch , C , D ) -> ph ) $=
      ( cif wceq wi wa iftrue eqeqan12d biimtrdi wn iffalse 4cases ) BCBDELZCFG
      LZMZANBCOUDDFMABCUBDUCFBDEPZCFGPZQHRBCSZOUDDGMABUGUBDUCGUECFGTZQIRBSZCOUD
      EFMAUICUBEUCFBDETZUFQJRUIUGOUDEGMAUIUGUBEUCGUJUHQKRUA $.
  $}

  $( There exists an element in a class excluding a singleton if and only if
     there exists an element in the original class not equal to the singleton
     element.  (Contributed by BTernaryTau, 15-Sep-2023.) $)
  exdifsn $p |- ( E. x x e. ( A \ { B } ) <-> E. x e. A x =/= B ) $=
    ( cv csn cdif wcel wex wne wa wrex eldifsn exbii df-rex bitr4i ) ADZBCEFGZA
    HPBGPCIZJZAHRABKQSAPBCLMRABNO $.

  ${
    $d A x $.  $d B x y $.  $d C x y $.
    $( Two ways of expressing "every element of ` A ` is an element of some
       member of ` B ` other than ` C ` ".  (Contributed by BTernaryTau,
       3-Nov-2026.) $)
    ssunidifsn $p |- ( A C_ U. ( B \ { C } ) <->
        A. x e. A E. y e. B ( x e. y /\ y =/= C ) ) $=
      ( csn cdif cuni wss cv wcel wral wne wrex dfss3 wex eldifsn anbi2i an12
      wa bitr4i exbii eluni df-rex 3bitr4i ralbii bitri ) CDEFGZHZIAJZUIKZACLUJ
      BJZKZULEMZTZBDNZACLACUIOUKUPACUMULUHKZTZBPULDKZUOTZBPUKUPURUTBURUMUSUNTZT
      UTUQVAUMULDEQRUSUMUNSUAUBBUJUHUCUOBDUDUEUFUG $.
  $}

  ${
    $d w x y z $.
    $( Alternate proof of ~ axnul , proved from propositional calculus,
       ~ ax-gen , ~ ax-4 , ~ ax-6 , and ~ ax-rep .
       (Proof modification is discouraged.)  (New usage is discouraged.)
       (Contributed by BTernaryTau, 27-Mar-2026.) $)
    axnulALT2 $p |- E. x A. y -. y e. x $=
      ( vw vz wel wn wal wex wfal wa wb weq wi ax-rep fal spfalw pm2.21i ax-gen
      mto exgen mpg intnan nex nbn albii exbii mpbir ) BAEZFZBGZAHUHCDEZIAGZJZC
      HZKZBGZAHZULBALZMZBGZAHUQCIDABCNUTAUSBULURULIOIAOPSZQRTUAUJUPAUIUOBUNUHUM
      CULUKVAUBUCUDUEUFUG $.
    $( $j usage 'axnulALT2' avoids 'ax-5' 'ax-7' 'ax-8' 'ax-9' 'ax-10' 'ax-11'
       'ax-12' 'ax-13' 'ax-ext' 'ax-sep' 'ax-nul'; $)
  $}

  ${
    f1fd.1 $e |- ( ph -> F : A -1-1-> B ) $.
    $( A one-to-one mapping is a mapping.  Deduction form of ~ f1f .
       (Contributed by BTernaryTau, 5-Dec-2026.) $)
    f1fd $p |- ( ph -> F : A --> B ) $=
      ( wf1 wf f1f syl ) ABCDFBCDGEBCDHI $.
  $}

  ${
    f1imfi.1 $e |- F : A -1-1-> B $.
    $( A one-to-one mapping is a mapping.  Inference form of ~ f1f .
       (Contributed by BTernaryTau, 25-Nov-2026.) $)
    f1imfi $p |- F : A --> B $=
      ( wf1 wf f1f ax-mp ) ABCEABCFDABCGH $.
  $}

  $( If the image under a one-to-one function exists, then the corresponding
     preimage also exists.  (Contributed by BTernaryTau, 21-Jun-2026.) $)
  f1preimaex $p |- ( ( F : A -1-1-> B /\ C C_ A /\ ( F " C ) e. V ) ->
      C e. _V ) $=
    ( wf1 wss cima wcel w3a ccnv cvv wfun df-f1 simprbi funimaexg sylan 3adant2
    wf wb wa f1imacnv eleq1d 3adant3 mpbid ) ABDFZCAGZDCHZEIZJDKZUHHZLIZCLIZUFU
    IULUGUFUJMZUIULUFABDSUNABDNOUJUHEPQRUFUGULUMTUIUFUGUAUKCLABCDUBUCUDUE $.

  ${
    $d B x $.  $d C x $.  $d F x $.
    $( Condition for a function value to equal the intersection of an image
       that contains it.  (Contributed by BTernaryTau, 23-Jun-2026.) $)
    fnfvintima $p |- ( ( F Fn A /\ B C_ A /\ C e. B ) ->
        ( ( F ` C ) = |^| ( F " B ) <-> A. x e. B ( F ` C ) C_ ( F ` x ) ) ) $=
      ( wfn wss wcel w3a cfv cima cint wceq cv wral fnssintima 3adant3 imbitrid
      eqimss wb wa biimprd fnfvima intss1 syl jctird eqss imbitrrdi impbid ) EB
      FZCBGZDCHZIZDEJZECKZLZMZUNANEJGACOZUQUNUPGZUMURUNUPSUJUKUSURTULABCUNEPQZR
      UMURUSUPUNGZUAUQUMURUSVAUMUSURUTUBUMUNUOHVABCEDUCUNUOUDUEUFUNUPUGUHUI $.
  $}

  ${
    $d x z $.  $d A y z $.
    fwfffun.1 $e |- F/ y ps $.
    fwfffun.2 $e |- ( ph -> A. x e. A E. y A. z e. A ( ps -> z = y ) ) $.
    fwfffun.3 $e |- F = { <. x , z >. | ( x e. A /\ z e. A /\ ps ) } $.
    $( If ` ps ` is function-like over ` A ` , then ` F ` matches its behavior.
       (Contributed by BTernaryTau, 28-Sep-2026.) $)
    fwfffun $p |- ( ph ->
        ( ( x e. A /\ z e. A /\ ps ) <-> ( x e. dom F /\ ( F ` x ) = z ) ) ) $=
      ( cv wcel w3a cop cdm cfv wfun wral sylibr bitr3id wceq wa eleq2i opabidw
      copab bitri wb wrmo weq wi wex rmo2 ralbii wmo wal funopab funeqi 3bitr4i
      2reu5lem2 wbr df-br funbrfv2b syl ) CKZFLEKZFLBMZVDVENZGLZAVDGOLVDGPVEUAU
      BZVHVGVFCEUEZLVFGVJVGJUCVFCEUDUFAGQZVHVIUGABEFUHZCFRZVKABEDUIUJEFRDUKZCFR
      VMIVLVNCFBEDFHULUMSVJQVFEUNCUOVKVMVFCEUPGVJJUQBCEFFUSURSVHVDVEGUTVKVIVDVE
      GVAVDVEGVBTVCT $.
  $}

  ${
    $d w z $.  $d A y z $.
    fwfffunres.1 $e |- F/ y ps $.
    fwfffunres.2 $e |- ( ph -> A. w e. A E. y A. z e. A ( ps -> z = y ) ) $.
    fwfffunres.3 $e |- F =
        ( { <. w , z >. | ( w e. A /\ z e. A /\ ps ) } |` x ) $.
    $( If ` ps ` is function-like over ` A ` , then ` F ` matches its behavior
       over ` x ` .  (Contributed by BTernaryTau, 28-Sep-2026.) $)
    fwfffunres $p |- ( ph -> ( ( z e. A /\ ( w e. A /\ w e. x /\ ps ) ) <->
        ( w e. dom F /\ ( F ` w ) = z ) ) ) $=
      ( cv wcel w3a wa cdm cfv wceq wb adantr copab eqid fwfffun cres cin dmeqi
      dmres eqtri elin2 baib fveq1i fvres eqtrid eqeq1d anbi12d adantl pm5.32da
      bitr4d ancom anbi1i 3bitri 13an22anass 3bitr4i simplbi pm4.71ri 3bitr4g
      an4 ) AFLZCLZMZVHGMZELZGMZBNZOZVJVHHPZMZVHHQZVLRZOZOVMVKVJBNOZVTAVJVNVTAV
      JOVNVHVNFEUAZPZMZVHWBQZVLRZOZVTAVNWGSVJABFDEGWBIJWBUBUCTVJVTWGSAVJVQWDVSW
      FVQVJWDVHVIWCVPVPWBVIUDZPVIWCUEHWHKUFWBVIUGUHUIZUJVJVRWEVLVJVRVHWHQWEVHHW
      HKUKVHVIWBULUMUNUOUPURUQVMVKOVJBOOZVJVKOVMBOOZWAVOWJVMVJOZVKBOZOVJVMOZWMO
      WKVMVKVJBVGWLWNWMVMVJUSUTVJVMVKBVGVAVMVKVJBVBVJVKVMBVBVCVTVJVQVJVSVQVJWDW
      IVDTVEVF $.
  $}

  ${
    ontr1i.1 $e |- C e. On $.
    ontr1i.2 $e |- A e. B $.
    ontr1i.3 $e |- B e. C $.
    $( Transitive law for ordinal numbers.  Inference form of ~ ontr1 .
       (Contributed by BTernaryTau, 19-Oct-2026.) $)
    ontr1i $p |- A e. C $=
      ( con0 wcel ontr1 mp2ani ax-mp ) CGHZACHZDLABHBCHMEFABCIJK $.
  $}

  ${
    eqsucidi.1 $e |- A e. V $.
    eqsucidi.2 $e |- B = suc A $.
    $( A set belongs to its successor.  Inference form of ~ sucidg with an
       equality hypothesis.  (Contributed by BTernaryTau, 19-Oct-2026.) $)
    eqsucidi $p |- A e. B $=
      ( csuc wcel sucidg ax-mp eleqtrri ) AAFZBACGAKGDACHIEJ $.
  $}

  ${
    suceldifsn0.1 $e |- A e. B $.
    suceldifsn0.2 $e |- A = suc C $.
    $( A successor that is a member of a set is also a member of that set with
       the empty set removed.  (Contributed by BTernaryTau, 19-Oct-2026.) $)
    suceldifsn0 $p |- A e. ( B \ { (/) } ) $=
      ( c0 csn cdif wcel wne csuc nsuceq0 eqnetri eldifsn mpbir2an ) ABFGHIABIA
      FJDACKFECLMABFNO $.
  $}

  $( The union of two ordinals is equal to their maximum.  (Contributed by
     BTernaryTau, 7-Oct-2026.) $)
  ordunmax $p |- ( ( Ord A /\ Ord B ) ->
      ( A u. B ) = if ( A C_ B , B , A ) ) $=
    ( word wa wss cun cif wceq wn ordtri2or2 ord ssequn2 imbitrdi iffalse eqtr3
    jca2 syl6 ssequn1 biimpi iftrue eqtr4d pm2.61d2 ) ACBCDZABEZABFZUDBAGZHZUCU
    DIZUEAHZUFAHZDUGUCUHUIUJUCUHBAEZUIUCUDUKABJKBALMUDBANPUEUFAOQUDUEBUFUDUEBHA
    BRSUDBATUAUB $.

  $( If an ordinal class is not a set, then it must be the proper class of all
     ordinals.  (Contributed by BTernaryTau, 9-Jun-2026.) $)
  ordprcon $p |- ( ( Ord A /\ -. A e. _V ) -> A = On ) $=
    ( word cvv wcel wn wa con0 wceq wo ordeleqon birani prcnel adantl orcnd ) A
    BZACDEZFAGDZAGHZOQRIPAJKPQEOAGLMN $.

  $( ` _om ` is either an ordinal set or the proper class of all ordinal sets,
     but not both.  This is a stronger version of ~ omon .  (Contributed by
     BTernaryTau, 25-Jan-2026.) $)
  xoromon $p |- ( _om e. On \/_ _om = On ) $=
    ( com con0 wcel wceq wo wa wn omon wi onprc prcnel ax-mp eleq1 mtbiri con2i
    wxo cvv imnan mpbi xor2 mpbir2an ) ABCZABDZPUBUCEUBUCFGZHUBUCGIUDUCUBUCUBBB
    CZBQCGUEGJBBKLABBMNOUBUCRSUBUCTUA $.
  $( $j usage 'xoromon' avoids 'ax-reg' 'ax-inf' 'ax-inf2'; $)

  $( Reconstruction of a member of a nested Cartesian product in terms of its
     ordered triple components.  (Contributed by BTernaryTau, 9-Oct-2026.) $)
  ot1st2nd $p |- ( A e. ( ( B X. C ) X. D ) -> A =
      <. ( 1st ` ( 1st ` A ) ) , ( 2nd ` ( 1st ` A ) ) , ( 2nd ` A ) >. ) $=
    ( cxp wcel c1st cfv c2nd cop cotp 1st2nd2 wceq xp1st syl opeq1d eqtrd df-ot
    eqtr4di ) ABCEZDEFZAAGHZGHZUBIHZJZAIHZJZUCUDUFKUAAUBUFJUGATDLUAUBUEUFUAUBTF
    UBUEMATDNUBBCLOPQUCUDUFRS $.

  ${
    $d A x y z $.  $d B x y z $.  $d C x y z $.  $d D x y z $.  $d E x y z $.
    omeueq.1 $e |- ( ph -> A e. On ) $.
    omeueq.2 $e |- ( ph -> A =/= (/) ) $.
    omeueq.3 $e |- ( ph -> B e. On ) $.
    omeueq.4 $e |- ( ph -> C e. A ) $.
    omeueq.5 $e |- ( ph -> D e. On ) $.
    omeueq.6 $e |- ( ph -> E e. A ) $.
    omeueq.7 $e |- ( ph -> ( ( A .o B ) +o C ) = ( ( A .o D ) +o E ) ) $.
    $( The division algorithm for ordinal multiplication ( ~ omeu ) produces a
       unique quotient and remainder.  (Contributed by BTernaryTau,
       5-Oct-2026.) $)
    omeueq $p |- ( ph -> ( B = D /\ C = E ) ) $=
      ( vx vy wceq wa co coa con0 vz cop cv comu wrex wmo weu wcel omcl syl2anc
      c0 wne onelon oacl omeu syl3anc eumo syl opeq1 eqeq2d oveq2 oveq1d eqeq1d
      anbi12d opeq2 eqid pm3.2i a1i 2rspcedvdw eqcomd jctil opex eqeq1 2rexbidv
      cvv anbi1d moi mp3an1 syl12anc wb opthg mpbid ) ACDUBZEFUBZPZCEPDFPQZAUAU
      CZNUCZOUCZUBZPZBWHUDRZWISRZBCUDRZDSRZPZQZOBUENTUEZUAUFZWCWJPZWPQZOBUENTUE
      ZWDWJPZWPQZOBUENTUEZWEAWRUAUGZWSABTUHZWOTUHZBUKULXFGAWNTUHZDTUHZXHAXGCTUH
      ZXIGIBCUIUJAXGDBUHZXJGJBDUMUJWNDUNUJHNOUABWOUOUPWRUAUQURAXAWCCWIUBZPZWNWI
      SRZWOPZQWCWCPZWOWOPZQZNOCDTBWHCPZWTXNWPXPXTWJXMWCWHCWIUSUTXTWMXOWOXTWLWNW
      ISWHCBUDVAVBVCVDWIDPZXNXQXPXRYAXMWCWCWIDCVEUTYAXOWOWOWIDWNSVAVCVDIJXSAXQX
      RWCVFWOVFVGVHVIAXDWDEWIUBZPZBEUDRZWISRZWOPZQWDWDPZYDFSRZWOPZQNOEFTBWHEPZX
      CYCWPYFYJWJYBWDWHEWIUSUTYJWMYEWOYJWLYDWISWHEBUDVAVBVCVDWIFPZYCYGYFYIYKYBW
      DWDWIFEVEUTYKYEYHWOWIFYDSVAVCVDKLAYIYGAWOYHMVJWDVFVKVIWCVOUHZWDVOUHZQWSXB
      XEQWEYLYMCDVLEFVLVGWRXBXEUAWCWDVOVOWGWCPZWQXANOTBYNWKWTWPWGWCWJVMVPVNWGWD
      PZWQXDNOTBYOWKXCWPWGWDWJVMVPVNVQVRVSAXKXLWEWFVTIJCDEFTBWAUJWB $.
  $}

  ${
    $d ph x y $.  $d C w z $.  $d A w x y z $.  $d B w x y z $.
    $d X w x y z $.  $d Y w x y z $.
    mpofvd.1 $e |- ( ph -> X e. ( A X. B ) ) $.
    mpofvd.2 $e |- ( ph -> Y e. V ) $.
    mpofvd.3 $e |- ( ( ph /\ X = <. x , y >. ) -> Y = C ) $.
    mpofvd.4 $e |- F = ( x e. A , y e. B |-> C ) $.
    $( Value of a two-argument function (usually an operation) in maps-to
       notation.  (Contributed by BTernaryTau, 18-Oct-2026.) $)
    mpofvd $p |- ( ph -> ( F ` X ) = Y ) $=
      ( vw vz wceq wcel wa wex cv cop cfv cxp syl idd jctird imdistanda 2eximdv
      elxpi mpd cvv wi elexd eqeq1 anbi1d 2exbidv anbi2d wmo moeq moani mosubop
      a1i copab cmpo coprab df-mpo dfoprab2 3eqtri vex biantrur eqtri fvopab3ig
      opabbii syl2anc ) AIBUAZCUAZUBZQZVPDRVQERSZJFQZSZSZCTBTZIGUCJQZAVSVTSZCTB
      TZWDAIDEUDZRWGKBCIDEUJUEAWFWCBCAVSVTWBAVSSZVTVTWAWIVTUFMUGUHUIUKAIULRJHRW
      DWEUMAIWHKUNLOUAZVRQZVTPUAZFQZSZSZCTBTZVSWNSZCTBTWDOPIJULHGWJIQZWOWQBCWRW
      KVSWNWJIVRUOUPUQWLJQZWQWCBCWSWNWBVSWSWMWAVTWLJFUOURURUQWPPUSWJULRZWNPBCWJ
      WMVTPPFUTVAVBVCGWPOPVDZWTWPSZOPVDGBCDEFVEWNBCPVFXANBCPDEFVGWNBCPOVHVIWPXB
      OPWTWPOVJVKVNVLVMVOUK $.
  $}

  ${
    $d ph x y $.  $d A x y $.  $d B x y $.  $d R x y $.  $d S x y $.
    $d Y x y $.
    mpofvopd.1 $e |- ( ph -> R e. A ) $.
    mpofvopd.2 $e |- ( ph -> S e. B ) $.
    mpofvopd.3 $e |- ( ph -> Y e. V ) $.
    mpofvopd.4 $e |- ( ( ph /\ <. R , S >. = <. x , y >. ) -> Y = C ) $.
    mpofvopd.5 $e |- F = ( x e. A , y e. B |-> C ) $.
    $( Value of a two-argument function (usually an operation) in maps-to
       notation at an ordered pair.  (Contributed by BTernaryTau,
       18-Oct-2026.) $)
    mpofvopd $p |- ( ph -> ( F ` <. R , S >. ) = Y ) $=
      ( cop opelxpd mpofvd ) ABCDEFIJGHQKAGHDELMRNOPS $.
  $}

  ${
    $d ph x y $.  $d A x y $.  $d B x y $.  $d R x y $.  $d S x y $.
    $d L x y $.
    mpofvop2d.1 $e |- ( ph -> R e. A ) $.
    mpofvop2d.2 $e |- ( ph -> S e. B ) $.
    mpofvop2d.3 $e |- ( ph -> L e. V ) $.
    mpofvop2d.4 $e |- ( ( ph /\ R = x ) -> K = C ) $.
    mpofvop2d.5 $e |- ( ( ph /\ S = y ) -> L = K ) $.
    mpofvop2d.6 $e |- F = ( x e. A , y e. B |-> C ) $.
    $( Value of a two-argument function (usually an operation) in maps-to
       notation at an ordered pair.  (Contributed by BTernaryTau,
       18-Oct-2026.) $)
    mpofvop2d $p |- ( ph -> ( F ` <. R , S >. ) = L ) $=
      ( cop wceq cv wa wcel wb opthg syl2anc ex anim12d sylbid eqtr ancoms syl6
      imp mpofvopd ) ABCDEFGHILKMNOAGHSBUAZCUAZSTZKFTZAUQJFTZKJTZUBZURAUQGUOTZH
      UPTZUBZVAAGDUCHEUCUQVDUDMNGHUOUPDEUEUFAVBUSVCUTAVBUSPUGAVCUTQUGUHUIUTUSUR
      KJFUJUKULUMRUN $.
  $}

  ${
    $d V y $.  $d A w y z $.  $d R w y z $.
    $( A strict order relation on an infinite set dominates that set.
       (Contributed by BTernaryTau, 14-Jul-2026.) $)
    soinfdom $p |- ( ( R Or A /\ R e. V /\ _om ~<_ A ) -> A ~<_ R ) $=
      ( vy vz vw wcel cdom wbr wa cv wne adantr cop cif wral wceq weq ancom2s
      wi wor com wex c0 infn0 n0 sylib csn cdif cen infdifsn ensymd cmpt wf1 wo
      eldifsn sotrine biimpd expr impd biimtrid iftrue biimpi eqeltrd wn bilani
      df-br wb iffalse eleq1d mpbird jaoi3 syl6 ralrimiv eldifsnneq neqcomd vex
      opth1 a1d opth simprbi pm2.24d jaeqifi syl5com rgen rgenw breq1 ifbieq12d
      eqid opeq1 opeq2 f1mpt sylanblrc f1domg syl5 endomtr syl3an132 3expia mpd
      impl exlimdv ancoms 3impa ) ABUAZBCGZUBAHIZABHIZXFXDXEJXGXFXEXDXGXFXEXDJZ
      JZDKZAGZDUCZXGXFXLXHXFAUDLXLAUEDAUFUGMXIXKXGDXFXHXKXGXFAAXJUHUIZUJIXHXKXM
      BHIZXGXFXMAAXJUKULXEXDXKXNXDXKJZXMBEXMEKZXJBIZXPXJNZXJXPNZOZUMZUNZXEXNXOX
      TBGZEXMPXTFKZXJBIZYDXJNZXJYDNZOZQZEFRZTZFXMPZEXMPYBXOYCEXMXOXPXMGZXQXJXPB
      IZUOZYCYMXPAGZXPXJLZJXOYOXPAXJUPXOYPYQYOXDXKYPYQYOTZXDYPXKYRXDYPXKJJYQYOA
      XPXJBUQURSUSUTVAXQYCYNXQXTXRBXQXRXSVBXQXRBGXPXJBVGVCVDXQVEZYNJYCXSBGZYNYT
      YSXJXPBVGVFYSYCYTVHYNYSXTXSBXQXRXSVIVJMVKVLVMVNYLEXMYKFXMYDXMGZDFRZVEZYIY
      JUUAYDXJYDAXJVOVPUUCYJTXQYEXRXSYFYGXRYFQYJUUCXPXJYDXJEVQZDVQZVRVSXRYGQZUU
      BYJUUFEDRUUBXPXJXJYDUUDUUEVTWAWBXSYFQUUBYJXJXPYDXJUUEUUDVRWBXSYGQZYJUUCUU
      GDDRYJXJXPXJYDUUEUUDVTWAVSWCWDWEWFEFXMBXTYHYAYAWIYJXQYEXRXSYFYGXPYDXJBWGX
      PYDXJWJXPYDXJWKWHWLWMXMBCYAWNWOWTAXMBWPWQWRXAWSSXBXC $.
  $}

  ${
    $d A r x $.
    $( The class of well-orders of a set ` A ` and its subsets is a set.
       (Contributed by BTernaryTau, 2-Aug-2026.) $)
    abweex $p |- ( A e. V ->
        { r | E. x ( x C_ A /\ r C_ ( x X. x ) /\ r We x ) } e. _V ) $=
      ( wcel cv wss cxp wwe w3a wex cab cpw cvv simp1 velpw sylibr simp2 ss2abi
      wa xpss12 syl2anc sstrd jca eximi simpr exlimiv sstri abid2 sqxpexg pwexd
      eqeltrid ssexg sylancr ) BCEZAFZBGZDFZUPUPHZGZUPURIZJZAKZDLZURBBHZMZEZDLZ
      GVHNEVDNEVDUPBMEZVGTZAKZDLVHVCVKDVBVJAVBVIVGVBUQVIUQUTVAOZABPQVBURVEGVGVB
      URUSVEUQUTVARVBUQUQUSVEGVLVLUPBUPBUAUBUCDVEPQUDUESVKVGDVJVGAVIVGUFUGSUHUO
      VHVFNDVFUIUOVENBCUJUKULVDVHNUMUN $.
  $}

  ${
    ordtypeon.1 $e |- F = OrdIso ( R , A ) $.
    $( A proper class with a set-like well-ordering is isomorphic to the proper
       class of all ordinal numbers.  (Contributed by BTernaryTau,
       9-Jun-2026.) $)
    ordtypeon $p |- ( ( R We A /\ R Se A /\ -. A e. _V ) ->
        F Isom _E , R ( On , A ) ) $=
      ( wwe wse cvv wcel wn w3a cdm wiso con0 ordtype 3adant3 wceq wb word oicl
      cep wa wf1o isof1o f1ovv 3syl notbid biimp3ar ordprcon sylancr isoeq4 syl
      mpbid ) ABEZABFZAGHZIZJZCKZATBCLZMATBCLZUMUNUSUPABCDNZOUQURMPZUSUTQUQURRU
      RGHZIZVBABCDSUMUNVDUPUMUNUAZVCUOVEUSURACUBVCUOQVAURATBCUCURACUDUEUFUGURUH
      UIURAMTBCUJUKUL $.
  $}

  ${
    $d F x y $.
    onf1we.1 $e |- R = { <. x , y >. | ( F ` x ) e. ( F ` y ) } $.
    $( If ` F ` maps ` A ` one-to-one into the ordinals, then ` R ` well-orders
       ` A ` .  (Contributed by BTernaryTau, 16-Sep-2026.) $)
    onf1we $p |- ( F : A -1-1-> On -> R We A ) $=
      ( con0 wf1 wwe crn cep wss f1f frnd epweon wess mpisyl cv cfv copab epeli
      wf1o wb f1f1orn wcel wbr fvex opabbii eqtr4i f1owe syl mpbird ) CGEHZCDIZ
      EJZKIZUMUOGLGKIUPUMCGECGEMNOUOGKPQUMCUOEUBUNUPUCCGEUDABCUODKEDARESZBRZESZ
      UEZABTUQUSKUFZABTFVAUTABUQUSUREUGUAUHUIUJUKUL $.
  $}

  ${
    $d A y $.  $d ph v x $.  $d D x y $.  $d D u v $.  $d R x y $.  $d S x y $.
    $d F x y $.  $d F u v $.  $d C u v x $.  $d S u v x $.
    fnrelpredd.1 $e |- ( ph -> F Fn A ) $.
    fnrelpredd.2 $e |- ( ph ->
        A. x e. A A. y e. A ( x R y <-> ( F ` x ) S ( F ` y ) ) ) $.
    fnrelpredd.3 $e |- ( ph -> C C_ A ) $.
    fnrelpredd.4 $e |- ( ph -> D e. A ) $.
    $( A function that preserves a relation also preserves predecessors.
       (Contributed by BTernaryTau, 16-Jul-2024.) $)
    fnrelpredd $p |- ( ph ->
        Pred ( S , ( F " C ) , ( F ` D ) ) = ( F " Pred ( R , C , D ) ) ) $=
      ( vu vv cfv wbr wceq wcel wa cima cpred crab wrex cab fvex dfpred3 elrabi
      cv anim1i reximi2 fvelimabd imbitrrid fveq2 breq1d biimpac adantll sylanb
      elrab breq1 rexlimiva jca2 biimpd adantrd wi w3a simpl a1i biimprcd simpr
      adantld 3jcad biimpri reximdv2 adantl sylcom impbid abbidv df-rab eqtr4di
      3impa syl6 eqtr4id wfun cdm wss wfn fnfun syl ssrab2 sstrid fndmd dfimafn
      sseqtrrd syl2anc eqtr4d dfpred3g sselda wral r19.21bi breq2 bibi12d rspcv
      wb breq2d adantr mpd syldan rabbidva eqtrd imaeq2d ) AIEUAZHFIPZUBZIBUIZI
      PZXMHQZBEUCZUAZIEGFUBZUAAXNNUIZIPZOUIZRZNXRUDZOUEZXSAXNYCXMHQZOXLUCZYFOXL
      HXMFIUFUGAYFYCXLSZYGTZOUEYHAYEYJOAYEYJAYEYIYGYEYIAYDNEUDZYDYDNXREYAXRSZYA
      ESZYDXQBYAEUHUJUKANDEYCIJLULZUMYDYGNXRYLYMYBXMHQZTZYDYGXQYOBYAEXOYARXPYBX
      MHXOYAIUNUOUSZYOYDYGYMYDYOYGYBYCXMHUTZUPUQURVAVBAYJYKYEAYIYKYGAYIYKYNVCVD
      YGYKYEVEYIYGYDYDNEXRYGYMYDTZYMYOYDVFYLYDTZYGYSYMYOYDYSYMVEYGYMYDVGVHYGYDY
      OYMYDYOYGYRVIVKYSYDVEYGYMYDVJVHVLYMYOYDYTYPYLYDYLYPYQVMUJWAWBVNVOVPVQVRYG
      OXLVSVTWCAIWDZXRIWEZWFXSYFRAIDWGUUAJDIWHWIAXRDUUBAXREDXQBEWJLWKADIJWLWNNO
      XRIWMWOWPAXTXRIAXTXOFGQZBEUCZXRAFDSZXTUUDRMBEGDFWQWIAUUCXQBEAXOESXODSZUUC
      XQXDZAEDXOLWRAUUFTXOCUIZGQZXPUUHIPZHQZXDZCDWSZUUGAUUMBDKWTAUUMUUGVEZUUFAU
      UEUUNMUULUUGCFDUUHFRZUUIUUCUUKXQUUHFXOGXAUUOUUJXMXPHUUHFIUNXEXBXCWIXFXGXH
      XIXJXKWP $.
  $}

  ${
    $d A x $.  $d B x y $.
    $( The cardinality function preserves predecessors.  (Contributed by
       BTernaryTau, 18-Jul-2024.) $)
    cardpred $p |- ( ( A C_ dom card /\ B e. dom card ) ->
        Pred ( _E , ( card " A ) , ( card ` B ) ) =
        ( card " Pred ( ~< , A , B ) ) ) $=
      ( vx vy ccrd cdm wss wcel wa csdm cep cv cen wbr con0 wrex cab cfv wral
      wf wfn cardf2 ffun funfnd mp1i wb epeli cardsdom2 bitr2id rgen2 a1i simpl
      fvex simpr fnrelpredd ) AEFZGZBUPHZIZCDUPABJKEDLZCLZMNDOPCQZOETZEUPUAUSCD
      UBVCEVBOEUCUDUEVAUTJNZVAERZUTERZKNZUFZDUPSCUPSUSVHCDUPUPVGVEVFHVAUPHUTUPH
      IVDVEVFUTEUMUGVAUTUHUIUJUKUQURULUQURUNUO $.
  $}

  ${
    $d A x y z $.
    $( Every nonempty class of numerable sets has a minimal element.
       (Contributed by BTernaryTau, 18-Jul-2024.) $)
    nummin $p |- ( ( A C_ dom card /\ A =/= (/) ) ->
        E. x e. A Pred ( ~< , A , x ) = (/) ) $=
      ( vy vz ccrd wss c0 wa cep cv wceq wrex wb wbr con0 ax-mp mpan wral wcel
      wn cdm wne cima cfv cpred csdm wfn cen cab wf cardf2 ffun funfnd fnimaeq0
      necon3bid biimprd imdistani fimass onssmin ssel anim12d ontri1 syl notbii
      wi epel bitr4di rgen2 r19.29r r19.26 bicom1 biimparc ralimi sylbir reximi
      sylancl adantl breq2 notbid ralbidv rexima adantr mpbid crab fvex dfpred3
      eqeq1i rabeq0 bitri rexbii sylibr ssel2 cardpred eqeq1d predss sstr bitrd
      sylancr syldan rexbidva ) BEUAZFZBGUBZHZEBUCZIAJZEUDZUEZGKZABLZBUFXFUEZGK
      ZABLZXDXBXEGUBZHZXJXBXCXNXBXNXCXBXEGBGEXAUGZXBXEGKBGKMCJZDJZUHNCOLDUIZOEU
      JZXPDCUKZXTEXSOEULUMPZXABEUNQUOUPUQXOXQXGINZTZCXERZABLZXJXOXQXRINZTZCXERZ
      DXELZYFXNYJXBXNXRXQFZCXERZYKYHMZCXERZHZDXELZYJXNYLDXELZYNDXERYPXEOFZXNYQX
      TYRYAXSOEBURPZDCXEUSQYMDCXEXEXRXESZXQXESZHZYKXQXRSZTZYHUUBXROSZXQOSZHZYKU
      UDMYRUUBUUGVEYSYRYTUUEUUAUUFXEOXRUTXEOXQUTVAPXRXQVBVCYGUUCDXQVFVDVGVHYLYN
      DXEVIVPYOYIDXEYOYKYMHZCXERYIYKYMCXEVJUUHYHCXEYMYHYKYKYHVKVLVMVNVOVCVQXBYJ
      YFMZXNXPXBUUIYBYIYEDAXABEXRXGKZYHYDCXEUUJYGYCXRXGXQIVRVSVTWAQWBWCXIYEABXI
      YCCXEWDZGKYEXHUUKGCXEIXGXFEWEWFWGYCCXEWHWIWJWKVCXBXJXMMXCXBXIXLABXBXFBSXF
      XASZXIXLMBXAXFWLXBUULHZXIEXKUCZGKZXLUUMXHUUNGBXFWMWNXBUUOXLMZUULXBXPXKXAF
      ZUUPYBXKBFXBUUQBUFXFWOXKBXAWPQXAXKEUNWRWBWQWSWTWBWC $.
  $}

  ${
    $d A x $.
    $( The Fundamental Theorem of Enumeration (see
~ https://sites.math.rutgers.edu/~~zeilberg/mamarim/mamarimPDF/enu.pdf ),
       extended to all sets.

       The expression ` U_ x e. A ( { x } X. B ) ` can be thought of as
       expressing an indexed disjoint union ` |_| x e. A B ` where each ` B `
       has its elements tagged with the set ` x ` that generated it.  See the
       comment directly before ~ undjudom for context on disjoint union as a
       representation of cardinal addition.

       This theorem is not limited to numerable sets, but it also does not
       depend on AC. See ~ 1enumcard for a version that uses the ` card `
       function, ~ 1enumkard for a version that uses the ` kard ` function ,
       and ~ 1enum for a version that uses an explicit sum of complex number
       1s.

       (Contributed by BTernaryTau, 26-Jun-2026.) $)
    1enumen $p |- ( A e. _V -> A ~~ U_ x e. A ( { x } X. 1o ) ) $=
      ( cvv wcel c1o cxp csn ciun cen xp1en ensymd iunid xpeq1i xpiundir eqtr3i
      cv breqtrdi ) BCDZBBEFZABAPGZEFHZIRSBBCJKABTHZEFSUAUBBEABLMABTENOQ $.
    $( $j usage '1enumen' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d A x $.
    $( The Fundamental Theorem of Enumeration (see
~ https://sites.math.rutgers.edu/~~zeilberg/mamarim/mamarimPDF/enu.pdf ),
       extended to all sets.

       The expression ` U_ x e. A ( { x } X. B ) ` can be thought of as
       expressing an indexed disjoint union ` |_| x e. A B ` where each ` B `
       has its elements tagged with the set ` x ` that generated it.  See the
       comment directly before ~ undjudom for context on disjoint union as a
       representation of cardinal addition.

       This theorem does not depend on AC, but it is only meaningful for
       numerable sets.  See ~ 1enumen and ~ 1enumkard for versions that are
       meaningful for non-numerable sets, and see ~ 1enum for a version that
       uses an explicit sum of complex number 1s.

       (Contributed by BTernaryTau, 26-Jun-2026.) $)
    1enumcard $p |- ( A e. _V ->
        ( card ` A ) = ( card ` U_ x e. A ( { x } X. 1o ) ) ) $=
      ( cvv wcel cv csn c1o cxp ciun cen wbr ccrd cfv wceq 1enumen carden2b syl
      ) BCDBABAEFGHIZJKBLMRLMNABOBRPQ $.
    $( $j usage '1enumcard' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  $( Value of the cumulative hierarchy of sets function at ` 1o ` .
     (Contributed by BTernaryTau, 24-Jan-2026.) $)
  r11 $p |- ( R1 ` 1o ) = 1o $=
    ( c1o cr1 cfv c0 csuc cpw df-1o fveq2i wlim wcel wceq r1dmlim 0ellim r1sucg
    cdm mp2b csn pw0 r10 pweqi df1o2 3eqtr4i 3eqtri ) ABCDEZBCZDBCZFZAAUDBGHBOZ
    IDUHJUEUGKLUHMDNPDFDQUGARUFDSTUAUBUC $.
  $( $j usage 'r11' avoids 'ax-rep' 'ax-reg'; $)

  $( Value of the cumulative hierarchy of sets function at ` 2o ` .
     (Contributed by BTernaryTau, 25-Jan-2026.) $)
  r12 $p |- ( R1 ` 2o ) = 2o $=
    ( c2o cr1 cfv c1o csuc cpw df-2o fveq2i cdm wlim wcel r1dmlim 1ellim r1sucg
    wceq mp2b c0 csn cpr pwpw0 r11 df1o2 eqtri pweqi df2o2 3eqtr4i 3eqtri ) ABC
    DEZBCZDBCZFZAAUHBGHBIZJDULKUIUKOLULMDNPQRZFQUMSUKATUJUMUJDUMUAUBUCUDUEUFUG
    $.
  $( $j usage 'r12' avoids 'ax-rep' 'ax-reg'; $)

  $( The rank of an ordinal number is itself.  (Contributed by BTernaryTau,
     3-Jul-2026.) $)
  onrankid $p |- ( A e. On <-> ( rank ` A ) = A ) $=
    ( con0 wcel cr1 cdm crnk cfv wceq r1fnon fndmi eleq2i rankonid bitr3i ) ABC
    ADEZCAFGAHNBABDIJKALM $.
  $( $j usage 'onrankid' avoids 'ax-reg'; $)

  ${
    $d A x $.  $d B x $.
    $( The rank of a finite well-founded set is less than a limit ordinal iff
       the ranks of all of its elements are less than that limit ordinal.
       (Contributed by BTernaryTau, 22-Jan-2026.) $)
    rankfilimb $p |- ( ( A e. Fin /\ A e. U. ( R1 " On ) /\ Lim B ) ->
        ( ( rank ` A ) e. B <-> A. x e. A ( rank ` x ) e. B ) ) $=
      ( cfn wcel cr1 con0 cima cuni wlim w3a crnk cfv cv wi rankelb 3ad2ant2 wa
      wral word limord ordtr1 syl 3ad2ant3 syland expcomd ralrimdv 3impb 3com23
      rankfilimbi 3expia 3impa impbid ) BDEZBFGHIEZCJZKZBLMZCEZANZLMZCEZABSZUQU
      SVBABUQUTBEZUSVBUQVDVAUREZUSVBUOUNVDVEOUPUTBPQUPUNVEUSRVBOZUOUPCTVFCUAVAU
      RCUBUCUDUEUFUGUNUOUPVCUSOUNUORZUPVCUSVGVCUPUSVGVCUPUSABCUJUHUIUKULUM $.
    $( $j usage 'rankfilimb' avoids 'ax-reg'; $)
  $}

  ${
    $d A x y $.  $d B x y $.
    $( A finite set appears in the cumulative hierarchy prior to a limit
       ordinal iff all of its elements appear in the cumulative hierarchy prior
       to that limit ordinal.  (Contributed by BTernaryTau, 22-Jan-2026.) $)
    r1filim $p |- ( ( A e. Fin /\ Lim B ) ->
        ( A e. U. ( R1 " B ) <-> A. x e. A x e. U. ( R1 " B ) ) ) $=
      ( vy cfn wcel wlim wa cr1 cima cuni cv wral cfv wrex ax-mp r1fun eluniima
      wtr wb wi r1tr trel ex reximdv wfun com12 ralrimiv r1filimi 3com23 3expia
      3imtr4g impbid2 ) BEFZCGZHBICJKZFZALZUPFZABMZUQUSABURBFZUQUSVABDLZINZFZDC
      OZURVCFZDCOZUQUSVAVDVFDCVAVDVFVCSVAVDHVFUAVBUBVCURBUCPUDUEIUFZUQVETQDCBIR
      PVHUSVGTQDCURIRPULUGUHUNUOUTUQUNUTUOUQABCUIUJUKUM $.
    $( $j usage 'r1filim' avoids 'ax-reg'; $)
  $}

  $( A set is a subset of the value of the cumulative hierarchy of sets
     function iff it is an element of the value at the successor.  (Contributed
     by BTernaryTau, 15-Jan-2026.) $)
  r1ssel $p |- ( B e. On -> ( A C_ ( R1 ` B ) <-> A e. ( R1 ` suc B ) ) ) $=
    ( con0 wcel csuc cr1 cfv cpw wss r1suc eleq2d fvex elpw2 bitr2di ) BCDZABEF
    GZDABFGZHZDAQIOPRABJKAQBFLMN $.
  $( $j usage 'r1ssel' avoids 'ax-reg'; $)

  ${
    $d w x y z $.
    $( Alternate proof of ~ axnul , proved from propositional calculus,
       ~ ax-gen , ~ ax-4 , ~ ax-5 , and ~ ax-inf2 .  (Contributed by
       BTernaryTau, 22-Jun-2025.)  (Proof modification is discouraged.)
       (New usage is discouraged.) $)
    axnulALT3 $p |- E. x A. y -. y e. x $=
      ( vz vw wel wn wal wa wex exsimpr weq wo wb ax-inf2 simpl eximii exlimiiv
      wi ) ACEZBAEFBGZHAIZTAICSTAJUASBCEDBEDAEDAKLMDGHBIRAGZHUACCABDNUAUBOPQ $.
    $( $j usage 'axnulALT3' avoids 'ax-6' 'ax-7' 'ax-8' 'ax-9' 'ax-10' 'ax-11'
       'ax-12' 'ax-13' 'ax-ext' 'ax-rep' 'ax-sep' 'ax-nul' 'ax-pow' 'ax-pr'
       'ax-un' 'ax-reg' 'ax-inf'; $)
  $}

  ${
    $d p t u v $.  $d p s w x z $.  $d p s w y z $.  $d n s t u w z $.
    $( Alternate proof of ~ axpr , proved from predicate calculus, ~ ax-rep ,
       and ~ ax-inf2 .  (Contributed by BTernaryTau, 26-Mar-2026.)
       (Proof modification is discouraged.)  (New usage is discouraged.) $)
    axprALT2 $p |- E. z A. w ( ( w = x \/ w = y ) -> w e. z ) $=
      ( vu vp vt vs vn vv wel wn wal wa wex weq wi elequ1 cv eximi w3a axprlem3
      wo wif wb elequ2 anbi12d cbvexvw elex2 anim2i sylbi 3ad2ant3 exlimiv ax-1
      ifptru biimprd anim12ii 19.37imv 3syl 3simpa notbid albidv cbvalvw bitrdi
      alnex anbi2i biimpi syl ifpfal jaod imbi2 syl5ibrcom alimdv mpi wrex wral
      eximdv ax-inf2 df-rex df-ral olc biimpr syl5 alimi equsalvw ralimi sylbir
      sylib sylanbr eximii r19.29r 3anass exbii sylbb2 exlimiiv ) EFKZGEKZLZGMZ
      GFKZEGKZNZGOZUAZEOZDAPZDBPZUCZDCKZQZDMZCOZFXEXIHFKZIHKZIOZXFXGUDZNZHOZUEZ
      DMZCOXLABCDIHFUBXEXTXKCXEXSXJDXEXJXSXHXRQXEXFXRXGXEXMXONZHOZXFXQQZHOXFXRQ
      XDYBEXCWPYBWSXCXMEHKZNZHOYBXBYEGHGHPWTXMXAYDGHFRGHEUFUGUHYEYAHYDXOXMIESHS
      UIUJTUKULUMYAYCHXMXFXMXOXPXMXFUNXOXPXFXOXFXGUOUPUQTXFXQHURUSXEXMXOLZNZHOZ
      XGXQQZHOXGXRQXEWPWSNZEOZYHXDYJEWPWSXCUTTYKXMXNLZIMZNZHOYHYJYNEHEHPZWPXMWS
      YMEHFRYOWSGHKZLZGMYMYOWRYQGYOWQYPEHGUFVAVBYQYLGIGIPYPXNGIHRVAVCVDUGUHYNYG
      HYNYGYMYFXMXNIVEVFVGTUKVHYGYIHXMXGXMYFXPXMXGUNYFXPXGXOXFXGVIUPUQTXGXQHURU
      SVJXIXRXHVKVLVMVQVNWSXCNZEFSZVOZXEFWSEYSVOZXCEYSVPZNZYTFYKWPWTJGKZJEKZJEP
      ZUCZUEZJMZNZGOZQEMZNUUCFFEGJVRYKUUAUULUUCWSEYSVSUULUUBUUAUULUUKEYSVPUUBUU
      KEYSVTUUKXCEYSUUJXBGUUIXAWTUUIUUFUUDQZJMXAUUHUUMJUUFUUGUUHUUDUUFUUEWAUUDU
      UGWBWCWDUUDXAJEJEGRWEWHUJTWFWGUJWIWJWSXCEYSWKWJYTWPYRNZEOXEYREYSVSXDUUNEW
      PWSXCWLWMWNWJWO $.
    $( $j usage 'axprALT2' avoids 'ax-10' 'ax-11' 'ax-12' 'ax-13' 'ax-ext'
       'ax-sep' 'ax-nul' 'ax-pow' 'ax-pr' 'ax-un' 'ax-reg' 'ax-inf'; $)
  $}

  ${
    $d x y $.
    $( The rank function maps the universe onto the ordinals.  (Contributed by
       BTernaryTau, 23-Jun-2026.) $)
    rankfo $p |- rank : _V -onto-> On $=
      ( vy vx cvv con0 crnk wfo wf cfv wceq wrex wral cr1 cima cuni rankf unir1
      cv feq2i mpbi wcel vex cdm biimpi r1fnon fndmi eqcomi eleq2s eqcomd fveq2
      rankonid rspceeqv sylancr rgen dffo3 mpbir2an ) CDEFCDEGZAQZBQZEHZIBCJZAD
      KLDMNZDEGUPOVACDEPRSUTADUQDTZUQCTUQUQEHZIUTAUAVBVCUQVCUQIZUQLUBZDUQVETVDU
      QUJUCVEDDLUDUEUFUGUHBUQCUSVCUQURUQEUIUKULUMBACDEUNUO $.
  $}

  $( The rank function is a function on the universe.  (Contributed by
     BTernaryTau, 23-Jun-2026.) $)
  rankfn $p |- rank Fn _V $=
    ( cvv con0 crnk wfo wfn rankfo fofn ax-mp ) ABCDCAEFABCGH $.

  ${
    $d A x y $.
    $( If every element in a transitive class is finite, then every element is
       also hereditarily finite.  (Contributed by BTernaryTau, 24-Jan-2026.)
       Use ` HF ` .  (Revised by BTernaryTau, 24-Oct-2026.) $)
    trssfihf $p |- ( ( Tr A /\ A C_ Fin ) -> A C_ HF ) $=
      ( vx vy wtr cfn wss wa chf cv wcel w3a wi weq eleq1w 3anbi1d imbi12d wral
      ssel2 ancoms a1d 3adant2 trel expcomd impcom 3adant3 simp2 simp3 ralrimiv
      a1i 3jcad ralim syl5 jcad elhf4 imbitrrdi setinds2 3expib com12 ssrdv ) A
      DZAEFZGZBAHBIZAJZVBVCHJZVDUTVAVEVDUTVAKZVELCIZAJZUTVAKZVGHJZLZBCBCMZVFVIV
      EVJVLVDVHUTVABCANOBCHNPVKCVCQZVFVCEJZVJCVCQZGVEVMVFVNVOVFVNLVMVDVAVNUTVAV
      DVNAEVCRSUAUIVFVICVCQVMVOVFVICVCVFVGVCJZVHUTVAVDUTVPVHLZVAUTVDVQUTVPVDVHA
      VGVCUBUCUDUEVFUTVPVDUTVAUFTVFVAVPVDUTVAUGTUJUHVIVJCVCUKULUMCVCUNUOUPUQURU
      S $.
  $}

  ${
    $d H w x y z $.
    $( The class of all hereditarily finite sets is the only class with the
       property that all sets are members of it iff they are finite and all of
       their elements are members of it.  (Contributed by BTernaryTau,
       24-Jan-2026.)  Use ` HF ` .  (Revised by BTernaryTau, 24-Oct-2026.) $)
    eqhf $p |- ( H = HF <->
        A. x ( x e. H <-> ( x e. Fin /\ A. y e. x y e. H ) ) ) $=
      ( vz vw chf cv wcel cfn wral wa wb wal elhf4 eleq2w2 wss alimi weq eleq1w
      wi wceq ralbidv anbi2d bibi12d mpbiri biimp wtr simpr imim2i ralrid dftr5
      alrimiv sylibr simpl df-ss trssfihf syl2anc syl biimpr imbi12d ra4v ralim
      imbi2d anim2d biimtrid adantl cbvraldva2 spvv syl9r sylcom setinds2 ssrdv
      anbi12d eqssd impbii ) CFUAZAGZCHZVQIHZBGZCHZBVQJZKZLZAMZVPWDAVPWDVQFHZVS
      VTFHZBVQJZKZLBVQNVPVRWFWCWIACFOVPWBWHVSVPWAWGBVQBCFOUBUCUDUEULWECFWEVRWCT
      ZAMZCFPZWDWJAVRWCUFQWKCUGZCIPZWLWKWBACJWMWKWBACWJVRWBTAWCWBVRVSWBUHUIQUJA
      BCUKUMWKVRVSTZAMWNWJWOAWCVSVRVSWBUNUIQACIUOUMCUPUQURWEWCVRTZAMZFCPWDWPAVR
      WCUSQWQDFCWQDGZFHZWRCHZTZTWQEGZFHZXBCHZTZTZDEDERZXAXEWQXGWSXCWTXDDEFSDECS
      UTVCXFEWRJWQXEEWRJZXAWQXEEWRVAXHWSWRIHZXDEWRJZKZWQWTWSXIXCEWRJZKXHXKEWRNX
      HXLXJXIXCXDEWRVBVDVEWPXKWTTADADRZWCXKVRWTXMVSXIWBXJADISXMWAXDBEVQWRBERZWA
      XDLXMBECSVFXMXNUNVGVMADCSUTVHVIVJVKVLURVNVO $.
  $}

  ${
    $d T x y $.  $d R v w y $.  $d U w x y $.  $d A v w x y z $.
    werankwe.1 $e |- S = { <. x , y >. | ( ( rank ` x ) e. ( rank ` y ) \/
        ( ( rank ` x ) = ( rank ` y ) /\ x R y ) ) } $.
    werankwe.2 $e |- ( w = ( rank ` x ) -> T = R ) $.
    werankwe.3 $e |- ( v = x -> U = R ) $.
    $( Construct a well-order given a relation ` R ( x ) ` that well-orders
       elements of the same rank.  (Contributed by BTernaryTau,
       16-Sep-2026.) $)
    werankwe $p |- ( A. x e. A R We { z e. A | ( rank ` z ) = ( rank ` x ) } ->
        S We A ) $=
      ( cv crnk cfv wceq wwe con0 cvv crab wral eqeq2d rabbidv weeq12d cbvralvw
      fveq2 cep wcel wbr wa wo copab fvex orbi1i opabbii eqtr4i fveqeq2 cbvrabv
      epeli eqtrdi rspccva cres wf wss wfo rankfo fof ax-mp fssres mp2an epweon
      ssv a1i fnwe2 sylbir ) CNZOPZANZOPZQZCFUAZGRZAFUBVRENZOPZQZCFUAZJRZEFUBZF
      HRWHWCEAFWDVSQZWGWBJGMWJWFWACFWJWEVTVRWDVSOUGUCUDZUEUFWIABDFSUHIHGOLHVTBN
      ZOPZUIZVTWMQVSWLGUJUKZULZABUMVTWMUHUJZWOULZABUMKWRWPABWQWNWOVTWMWLOUNUTUO
      UPUQWHWMVTQZBFUAZGREVSFWJWGWTJGMWJWGWBWTWKWAWSCBFVQWLVTOURUSVAUEVBFSOFVCV
      DZWITSOVDZFTVEXATSOVFXBVGTSOVHVIFVMTSFOVJVKVNSUHRWIVLVNVOVP $.
  $}

  ${
    $d R v w x y $.  $d A v w x y z $.
    werankwe2.1 $e |- S = { <. x , y >. | ( ( rank ` x ) e. ( rank ` y ) \/
        ( ( rank ` x ) = ( rank ` y ) /\ x R y ) ) } $.
    $( Construct a well-order given a relation that well-orders elements of the
       same rank.  See ~ werankwe for a version where ` R ` can depend on
       ` w ` .  (Contributed by BTernaryTau, 18-Sep-2026.) $)
    werankwe2 $p |- ( A. w e. A R We { z e. A | ( rank ` z ) = ( rank ` w ) }
        -> S We A ) $=
      ( vv cv crnk cfv wceq crab wwe con0 cep eqidd wbr cvv wral wa copab epeli
      wcel fvex orbi1i opabbii eqtr4i weq eqeq2d rabbidv fveqeq2 cbvrabv eqtrdi
      wo fveq2 weeq12d rspccva wf wss wfo rankfo fof ax-mp ssv fssres mp2an a1i
      cres epweon fnwe2 ) CJZKLZDJZKLZMZCENZFOZDEUAZABIEPQFGFKIJAJZKLZMFRGWBBJZ
      KLZUEZWBWDMWAWCFSUBZUPZABUCWBWDQSZWFUPZABUCHWIWGABWHWEWFWBWDWCKUFUDUGUHUI
      VSWDWBMZBENZFODWAEDAUJZVRWKFFWLFRWLVRVNWBMZCENWKWLVQWMCEWLVPWBVNVOWAKUQUK
      ULWMWJCBEVMWCWBKUMUNUOURUSEPKEVJUTZVTTPKUTZETVAWNTPKVBWOVCTPKVDVEEVFTPEKV
      GVHVIPQOVTVKVIVL $.
  $}

  ${
    $d S w z $.  $d A w x y $.  $d A w x z $.  $d A u v x y $.
    rankse.1 $e |- S = { <. x , y >. | ( ( rank ` x ) e. ( rank ` y ) \/
        ( ( rank ` x ) = ( rank ` y ) /\ ph ) ) } $.
    $( Construct a relation that is set-like on any class.  (Contributed by
       BTernaryTau, 18-Sep-2026.) $)
    rankse $p |- S Se A $=
      ( vv vu vw vz cv wbr crab cvv wcel wral crnk cfv wceq nfcv wse wss rankon
      con0 wrex wi rgenw fveq2 sseq1d ralrab2 mpbir sseq2 ralbidv mp2an bndrank
      id rspcev ax-mp wa wo simpl orim2i copab cop breqi opabidw 3bitri onsseli
      df-br 3imtr4i a1i ss2rabi ssexi nfopab1 nfcxfr nfbr cbvrabw eleq1i ralbii
      breq1 nfopab2 nfrabw nfel1 breq2 rabbidv eleq1d cbvralw df-se 3bitr4ri
      nfv ) DEUAZBKZCKZELZBDMZNOZCDPZWPCDWOWLQRZWMQRZUBZBDMZGKZQRZHKZUBZGXAPZHU
      DUEZXANOWSUDOXCWSUBZGXAPZXGWMUCZXIWTWTUFZBDPXKBDWTUPUGWTXHWTGBDXBWLSXCWRW
      SXBWLQUHUIUJUKXFXIHWSUDXDWSSXEXHGXAXDWSXCULUMUQUNHGXAUOURWNWTBDWNWTUFWLDO
      WRWSOZWRWSSZAUSZUTZXLXMUTWNWTXNXMXLXMAVAVBWNWLWMXOBCVCZLWLWMVDXPOXOWLWMEX
      PFVEWLWMXPVIXOBCVFVGWRWSWLUCXJVHVJVKVLVMUGWLIKZELZBDMZNOZIDPJKZXQELZJDMZN
      OZIDPWQWKXTYDIDXSYCNXRYBBJDBDTJDTXRJWJBYAXQEBYATBEXPFXOBCVNVOBXQTVPWLYAXQ
      EVTVQVRVSWPXTCIDWPIWJCXSNXRCBDCWLXQECWLTCEXPFXOBCWAVOCXQTVPCDTWBWCWMXQSZW
      OXSNYEWNXRBDWMXQWLEWDWEWFWGIJDEWHWIUK $.
  $}

  ${
    scotteqi.1 $e |- A = B $.
    $( Equality theorem for the Scott operation.  Inference form of ~ scotteq .
       (Contributed by BTernaryTau, 3-Jul-2026.) $)
    scotteqi $p |- Scott A = Scott B $=
      ( wceq cscott scotteq ax-mp ) ABDAEBEDCABFG $.
  $}

  ${
    $d A x y $.  $d B x y $.
    $( Membership in a Scott's trick set.  (Contributed by BTernaryTau,
       3-Jul-2026.) $)
    elscott $p |- ( A e. Scott B <->
        ( A e. B /\ A. x e. B ( rank ` A ) C_ ( rank ` x ) ) ) $=
      ( vy crnk cfv wss wral cscott wceq fveq2 sseq1d ralbidv df-scott elrab2
      cv ) DPZEFZAPEFZGZACHBEFZSGZACHDBCCIQBJZTUBACUCRUASQBEKLMDACNO $.
  $}

  ${
    $d A x y $.
    $( Alternate definition of a Scott's trick set.  (Contributed by
       BTernaryTau, 8-Jul-2026.) $)
    dfscott2 $p |- Scott A = { x e. A | ( rank ` x ) = |^| ( rank " A ) } $=
      ( vy cscott cv crnk cfv wss wral crab cima cint wceq df-scott cvv wcel wb
      wfn rankfn ssv fnfvintima mp3an12 rabbiia eqtr4i ) BDAEZFGZCEFGHCBIZABJUF
      FBKLMZABJACBNUHUGABFORBOHUEBPUHUGQSBTCOBUEFUAUBUCUD $.
  $}

  ${
    $d A x $.
    $( Alternate definition of a Scott's trick set.  (Contributed by
       BTernaryTau, 10-Jul-2026.) $)
    dfscott3 $p |- Scott A = ( A i^i ( R1 ` suc |^| ( rank " A ) ) ) $=
      ( vx cscott cv crnk cfv cima wceq cr1 cin wtru wcel wb wss cvv con0 ax-mp
      c0 wne bitr4di cint crab dfscott2 wn wa wfn rankfn fnfvima mp3an12 intss1
      csuc ssv syl ne0i cdm wfo wf rankfo fdmi ineq1i inv2 eqtri neeq1i biimpri
      imadisjlnd fimass oninton mpan ssrankr1 4syl mpbid biantrurd rankr1 eqcom
      fof vex adantl rabbi2dva mptru eqtr4i ) ACBDZEFZEAGZUAZHZBAUBZAWDUKIFZJZB
      AUCWHWFHKWEBAWGWAALZWAWGLZWEMKWIWJWDWBHZWEWIWJWAWDIFLUDZWJUEWKWIWLWJWIWDW
      BNZWLWIWBWCLZWMEOUFAONWIWNUGAULOAEWAUHUIWBWCUJUMWIARSZWCRSZWDPLZWMWLMAWAU
      NWOEAEUOZAJZRSWOWSARWSOAJAWROAOPEOPEUPOPEUQZUROPEVOQZUSUTAVAVBVCVDVEWCPNZ
      WPWQWTXBXAOPEAVFQWCVGVHWAWDBVPZVIVJVKVLWAWDXCVMTWBWDVNTVQVRVSVT $.
  $}

  ${
    $d A x $.  $d B x $.
    $( Membership in a Scott's trick set.  (Contributed by BTernaryTau,
       10-Jul-2026.) $)
    elscott2 $p |- ( A e. Scott B <->
        ( A e. B /\ ( rank ` A ) = |^| ( rank " B ) ) ) $=
      ( vx cv crnk cfv cima cint wceq cscott fveqeq2 dfscott2 elrab2 ) CDZEFEBG
      HZIAEFOICABBJNAOEKCBLM $.
  $}

  ${
    $d A x $.  $d B x $.
    $( The rank of an element in a Scott's trick set.  (Contributed by
       BTernaryTau, 8-Jul-2026.) $)
    elscottrank $p |- ( A e. Scott B -> ( rank ` A ) = |^| ( rank " B ) ) $=
      ( vx cscott wcel crnk cfv cima cint wceq fveqeq2 dfscott2 elrab2 simprbi
      cv ) ABDZEABEAFGFBHIZJZCOZFGQJRCABPSAQFKCBLMN $.
  $}

  $( Elements in a Scott's trick set have the same rank.  (Contributed by
     BTernaryTau, 9-Jul-2026.) $)
  elscottrankeq $p |- ( ( A e. Scott C /\ B e. Scott C ) ->
        ( rank ` A ) = ( rank ` B ) ) $=
    ( cscott wcel wa crnk cfv simpl simpr scottelrankd eqssd ) ACDZEZBMEZFZAGHB
    GHPCABNOIZNOJZKPCBARQKL $.

  ${
    $d A x $.  $d B x $.  $d C x $.
    $( Relationship between the ranks of an element in a Scott's trick set and
       an element in the input class.  (Contributed by BTernaryTau,
       3-Jul-2026.) $)
    elscottrankss $p |- ( ( A e. Scott B /\ C e. B ) ->
        ( rank ` A ) C_ ( rank ` C ) ) $=
      ( vx cscott wcel crnk cfv cv wss wral elscott simprbi wceq sseq2d rspccva
      fveq2 sylan ) ABEFZAGHZDIZGHZJZDBKZCBFTCGHZJZSABFUDDABLMUCUFDCBUACNUBUETU
      ACGQOPR $.
  $}

  $( If a member of the input class has the same rank as a member of the
     Scott's trick set, then it is also a member of the Scott's trick set.
     (Contributed by BTernaryTau, 10-Jul-2026.) $)
  scottrankeqel $p |- ( ( A e. Scott B /\ C e. B /\
      ( rank ` C ) = ( rank ` A ) ) -> C e. Scott B ) $=
    ( cscott wcel crnk wceq cima cint elscottrank 3ad2ant1 eqtr 3ad2antl3 mpdan
    cfv w3a wb elscott2 baib 3ad2ant2 mpbird ) ABDZEZCBEZCFOZAFOZGZPZCUBEZUEFBH
    IZGZUHUFUJGZUKUCUDULUGABJKUGUCULUKUDUEUFUJLMNUDUCUIUKQUGUIUDUKCBRSTUA $.

  $( If a member of the input class is not a member of the Scott's trick set,
     then its rank is greater than the rank of a member of the Scott's trick
     set.  (Contributed by BTernaryTau, 10-Jul-2026.) $)
  nelscottrankgt $p |- ( ( A e. Scott B /\ C e. B /\ -. C e. Scott B ) ->
      ( rank ` A ) e. ( rank ` C ) ) $=
    ( cscott wcel w3a crnk cfv wss wne elscottrankss 3adant3 wceq scottrankeqel
    wn wa 3expia necon3bd con0 rankon 3impia necomd wb onelpss mp2an sylanbrc )
    ABDZEZCBEZCUGEZOZFZAGHZCGHZIZUMUNJZUMUNEZUHUIUOUKABCKLULUNUMUHUIUKUNUMJUHUI
    PUJUNUMUHUIUNUMMUJABCNQRUAUBUMSEUNSEUQUOUPPUCATCTUMUNUDUEUF $.

  ${
    $d A x y $.
    $( Applying Scott's trick to a singleton leaves it unchanged.  (Contributed
       by BTernaryTau, 3-Jul-2026.) $)
    scottsn $p |- Scott { A } = { A } $=
      ( vx vy csn cscott cv crnk cfv wss wral crab df-scott wcel wa velsn eqtr3
      wceq syl2anb fveq2 eqimssd syl ralrimiva rabeqc eqtri ) ADZEBFZGHZCFZGHZI
      ZCUEJZBUEKUEBCUELUKBUEUFUEMZUJCUEULUHUEMZNUFUHQZUJULUFAQUHAQUNUMBAOCAOUFU
      HAPRUNUGUIUFUHGSTUAUBUCUD $.
  $}

  ${
    $d A x y $.
    $( Obsolete version of ~ scott0b as of 18-Jul-2026.  (Contributed by
       BTernaryTau, 3-Jul-2026.)  (Proof modification is discouraged.)
       (New usage is discouraged.) $)
    scott0bOLD $p |- ( A = (/) <-> Scott A = (/) ) $=
      ( vx vy c0 wceq crnk cfv wss wral cscott scott0OLD df-scott eqeq1i bitr4i
      cv crab ) ADEBOFGCOFGHCAIBAPZDEAJZDEBCAKRQDBCALMN $.
  $}

  $( If the input class has elements, then the Scott's trick set is not empty.
     (Contributed by BTernaryTau, 23-Aug-2026.) $)
  elscottn0 $p |- ( A e. B -> Scott B =/= (/) ) $=
    ( wcel c0 wne cscott ne0i scott0b necon3bii sylib ) ABCBDEBFZDEBAGBDKDBHIJ
    $.

  ${
    $d A x y $.
    $( If the empty set is an element of the input class, then the Scott's
       trick set is the singleton of the empty set.  (Contributed by
       BTernaryTau, 23-Aug-2026.) $)
    0elscott $p |- ( (/) e. A -> Scott A = { (/) } ) $=
      ( vx vy c0 wcel cscott wceq csn wss wo cv crnk cfv wral fveq2 sseq2d ss0b
      wi con0 0elon onrankid mpbi sseq2i rankeq0 3bitr4i bitrdi rspcv ralrimivw
      vex crab df-scott sseq1i rabsssn bitri sylibr sssn sylib elscottn0 neneqd
      orcnd ) DAEZAFZDGZVBDHZGZVAVBVDIZVCVEJVABKZLMZCKZLMZIZCANZVGDGZRZBANZVFVA
      VNBAVKVMCDAVIDGZVKVHDLMZIZVMVPVJVQVHVIDLOPVHDIVHDGVRVMVHQVQDVHDSEVQDGTDUA
      UBUCVGBUIUDUEUFUGUHVFVLBAUJZVDIVOVBVSVDBCAUKULVLBADUMUNUOVBDUPUQVAVBDDAUR
      USUT $.
  $}

  ${
    $d A x $.
    $( The rank of a nonempty Scott's trick set.  (Contributed by BTernaryTau,
       8-Jul-2026.) $)
    rankscott $p |- ( A =/= (/) -> ( rank ` Scott A ) = suc |^| ( rank " A ) )
        $=
      ( vx c0 wne cv cscott wcel wex crnk cima cint csuc wceq scott0b necon3bii
      cfv n0 sylbb id scottrankd elscottrank suceqd eqtrd exlimiv syl ) ACDZBEZ
      AFZGZBHZUHIPZIAJKZLZMZUFUHCDUJACUHCANOBUHQRUIUNBUIUKUGIPZLUMUIAUGUISTUIUO
      ULUGAUAUBUCUDUE $.
  $}

  ${
    $d A x $.  $d B x $.
    $( An upper bound on the rank of a Scott's trick set.  (Contributed by
       BTernaryTau, 4-Jul-2026.) $)
    rankscottu $p |- ( A e. B -> ( rank ` Scott B ) C_ suc ( rank ` A ) ) $=
      ( vx cv cscott wcel wex crnk cfv csuc wi wa wceq id word rankon onordi c0
      wss sylbi scottrankd adantr elscottrankss ordsucsssuc mp2an sylib eqsstrd
      wb ex exlimiv neq0 con1bii scottex rankeq0 0ss sseq1 mpbiri a1d pm2.61i
      wn ) CDZBEZFZCGZABFZVBHIZAHIZJZSZKZVCVJCVCVEVIVCVELZVFVAHIZJZVHVCVFVMMVEV
      CBVAVCNUAUBVKVLVGSZVMVHSZVABAUCVLOVGOVNVOUHVLVAPQVGAPQVLVGUDUEUFUGUIUJVDU
      TZVIVEVPVBRMZVIVQVDCVBUKULVQVFRMZVIVBBUMUNVRVIRVHSVHUOVFRVHUPUQTTURUS $.
  $}

  $( Relationship between a Scott's trick set and the cumulative hierarchy.
     (Contributed by BTernaryTau, 3-Jul-2026.) $)
  scottssr1 $p |- ( A e. B -> Scott B C_ ( R1 ` suc ( rank ` A ) ) ) $=
    ( wcel cscott crnk cfv csuc wss rankscottu wb rankon onsuci scottex rankr1b
    cr1 con0 ax-mp sylibr ) ABCBDZEFAEFZGZHZSUAOFHZABIUAPCUCUBJTAKLSUABMNQR $.

  ${
    $d A x y $.
    $( The Scott operation is idempotent.  (Contributed by BTernaryTau,
       23-Aug-2026.) $)
    scottidm $p |- Scott Scott A = Scott A $=
      ( vx vy cscott scottss cv wcel crnk cfv wss wral elscott ssralv simplbiim
      wa wi ax-mp ancli sylibr ssriv eqssi ) ADZDZUBUBEBUBUCBFZUBGZUEUDHICFHIJZ
      CUBKZOUDUCGUEUGUEUDAGUFCAKZUGCUDALUBAJUHUGPAEUFCUBAMQNRCUDUBLSTUA $.
  $}

  $( The Scott's trick set of a transitive class is also transitive.
     (Contributed by BTernaryTau, 20-Oct-2026.) $)
  trscott $p |- ( Tr A -> Tr Scott A ) $=
    ( wtr crnk cima cint csuc cr1 cfv cscott r1tr trin mpan2 wceq dfscott3 treq
    cin wb ax-mp sylibr ) ABZACADEFZGHZPZBZAIZBZTUBBUDUAJAUBKLUEUCMUFUDQANUEUCO
    RS $.

  ${
    $d ph x y $.  $d A x y $.  $d B x y $.  $d R x y $.
    erscottd.1 $e |- ( ph -> R Er V ) $.
    erscottd.2 $e |- ( ph -> A e. V ) $.
    $( Applying the Scott operation to equivalence classes preserves their
       equality property.  (Contributed by BTernaryTau, 20-Oct-2026.) $)
    erscottd $p |- ( ph ->
        ( A R B <-> Scott { x | x R A } = Scott { x | x R B } ) ) $=
      ( vy wbr cv cab wceq wa w3a 3ad2ant1 wcel c0 wn breq1 cscott simp3 3expia
      wer simp2 ertrd ertr4d impbid abbidv scotteqd wex erref elabd n0i scott0b
      syl sylnib cin disjeq0 biimpcd simpl con3i nsyli wne df-ne ndisj imbitrdi
      bitr3i mpan9 elscottab 3ad2ant2 3ad2ant3 ertr3d 3expib exlimdv adantr mpd
      wi impbida ) ACDEJZBKZCEJZBLZUAZWADEJZBLZUAZMZAVTNZWCWFWIWBWEBWIWBWEAVTWB
      WEAVTWBOWACDEFAVTFEUDZWBGPAVTWBUBAVTWBUEUFUCAVTWEWBAVTWEOWADCEFAVTWJWEGPA
      VTWEUBAVTWEUEUGUCUHUIUJAWHNIKZWDQZWKWGQZNZIUKZVTAWDRMZSZWHWOAWCRMZWPACWCQ
      WRSAWBCCEJBCFHACEFGHULWACCETUMWCCUNUPWCUOUQWHWQWDWGURZRMZSZWOWHWTWPWGRMZN
      ZWQWTWHXCWDWGUSUTXCWPWPXBVAVBVCXAWSRVDWOWSRVEIWDWGVFVHVGVIAWOVTVRWHAWNVTI
      AWLWMVTAWLWMOCWKDEFAWLWJWMGPWLAWKCEJZWMWBXDBIWAWKCETVJVKWMAWKDEJZWLWEXEBI
      WAWKDETVJVLVMVNVOVPVQVS $.
  $}

  ${
    $d ph x $.  $d A x $.  $d B x $.  $d R x $.
    ecscottd.1 $e |- ( ph -> R Er V ) $.
    ecscottd.2 $e |- ( ph -> A e. V ) $.
    $( Applying the Scott operation to equivalence classes preserves their
       equality property.  (Contributed by BTernaryTau, 20-Oct-2026.) $)
    ecscottd $p |- ( ph -> ( A R B <-> Scott [ A ] R = Scott [ B ] R ) ) $=
      ( vx wcel wbr cec cscott wceq wb wa cab adantr dfec2 c0 sylib cv erscottd
      syl ersymb abbidv eqtrd scotteqd sylan9eqr eqeq12d bitr4d wer simpr ercl2
      wn stoic1a wne cdm erdm ecdmn0 scott0b necon3bii eleq2d notbid necon2bbii
      eleqtrrd biimpar sylibr neeqtrrd neneqd 2falsed pm2.61dan ) ACEIZBCDJZBDK
      ZLZCDKZLZMZNAVLOZVMHUAZBDJZHPZLZVTCDJZHPZLZMZVRAVMWGNVLAHBCDEFGUBQVSVOWCV
      QWFAVOWCMVLAVNWBAVNBVTDJZHPZWBABEIVNWIMGHBDERUCAWHWAHABVTDEFUDUEUFUGQVSVP
      WEVLAVPCVTDJZHPWEHCDERAWJWDHACVTDEFUDUEUHUGUIUJAVLUNZOZVMVRAVMVLAVMOBCDEA
      EDUKZVMFQAVMULUMUOWLVOVQWLVOSVQAVOSUPZWKAVNSUPZWNABDUQZIWOABEWPGAWMWPEMFE
      DURUCZVEBDUSTVNSVOSVNUTVATQWLVPSMZVQSMWLCWPIZUNZWRAWTWKAWSVLAWPECWQVBVCVF
      WSVPSCDUSVDVGVPUTTVHVIVJVK $.
  $}

  ${
    $d f w x $.  $d f v x $.  $d f w y z $.
    $( Axiom of Choice equivalent: every set can be mapped one-to-one into the
       ordinals.  (Contributed by BTernaryTau, 16-Sep-2026.) $)
    dfac15 $p |- ( CHOICE <-> A. x E. f f : x -1-1-> On ) $=
      ( vv vw vy vz wac con0 wf1 wex wal cen wbr wcel syl alimi sylbi wwe cfv
      cv wrex dfac10c wss onss wf1o ensymb bren bitri f1of1 sylan expcom eximdv
      wi f1ss biimtrid rexlimiv copab eqid onf1we cxp cin weinxp vex xpex inex2
      weeq1 spcev exlimiv dfac8 sylibr impbii ) GATZHBTZIZBJZAKZGCTZVLLMZCHUAZA
      KVPACUBVSVOAVRVOCHVQHNVQHUCZVRVOUMVQUDVRVLVQVMUEZBJZVTVOVRVLVQLMWBVQVLUFV
      LVQBUGUHVTWAVNBWAVTVNWAVLVQVMIVTVNVLVQVMUIVLVQHVMUNUJUKULUOOUPPQVPVLDTZRZ
      DJZAKGVOWEAVNWEBVNVLETVMSFTVMSNEFUQZRZWEEFVLWFVMWFURUSWGVLWFVLVLUTZVAZRZW
      EVLWFVBWDWJDWIWHWFVLVLAVCZWKVDVEVLWCWIVFVGQOVHPADVIVJVK $.
    $( $j usage 'dfac15' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d r v x $.  $d w x y z $.
    $( Axiom of Choice equivalent: for every pair of sets, one is dominated by
       the other (see also ~ entri3 ).  (Contributed by BTernaryTau,
       17-Sep-2026.) $)
    dfac16 $p |- ( CHOICE <-> A. x A. y ( x ~<_ y \/ y ~<_ x ) ) $=
      ( vw vz vr vv wac cv cdom wbr wo wal cen con0 wrex dfac10c wcel wa wn wb
      wi csdm domtriord xor3 nbior sylbir ensym endomtr sylan ex domentr expcom
      syl sylan9 sdomdom syl2an sylan9r orim12d an4s rexlimdvaa alimdv biimtrid
      mpan9 rexlimiva com12 pm2.43i wwe wex char cfv breq2 harcl a1i fvex breq1
      wceq orbi12d harndom olcnd rspcedvdw ac10ct alimi dfac8 sylibr impbii
      spcv ) GAHZBHZIJZWHWGIJZKZBLZALZGWMGCHZWGMJZCNOZALGWMACPGWPWLAWPGWLWOGWLU
      ACNGDHZWHMJZDNOZBLWNNQZWORZWLBDPXAWSWKBXAWRWKDNWTWQNQZWOWRWKWTXBRZWNWQIJZ
      WQWNUBJZKZWOWRRZWKXCXDXESTZXFWNWQUCXHXDXETSXFXDXEUDXDXEUEUFUMXGXDWIXEWJWO
      XDWGWQIJZWRWIWOXDXIWOWGWNMJXDXIWNWGUGWGWNWQUHUIUJXIWRWIWGWQWHUKULUNWRXEWH
      WNIJZWOWJWRXEXJWRWHWQMJWQWNIJXJXEWQWHUGWQWNUOWHWQWNUHUPUJXJWOWJWHWNWGUKUL
      UQURVCUSUTVAVBVDVEVAVBVFWMWGEHVGEVHZALGWLXKAWLWGFHZIJZFNOXKWLXMWGWGVIVJZI
      JZFXNNXLXNWGIVKXNNQWLWGVLVMWLXOXNWGIJZWKXOXPKBXNWGVIVNWHXNVPWIXOWJXPWHXNW
      GIVKWHXNWGIVOVQWFXPSWLWGVRVMVSVTEFWGWAUMWBAEWCWDWE $.
    $( $j usage 'dfac16' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d u v x $.  $d u v y $.  $d u v z $.
    $( Lemma for ~ ackmb and ~ axac2b .  (Contributed by BTernaryTau,
       26-Oct-2026.) $)
    ackmblem $p |- ( E. y A. z E. v A. u ( ( y e. x /\ ( z e. y ->
        ( ( v e. x /\ -. y = v ) /\ z e. v ) ) ) \/ ( -. y e. x /\ ( z e. x ->
        ( ( v e. z /\ v e. y ) /\ ( ( u e. z /\ u e. y ) -> u = v ) ) ) ) ) <->
        E. y A. z E. v A. u ( ( y e. x /\ ( z e. y -> ( ( v e. x /\
        -. y = v ) /\ z e. v ) ) ) \/ ( -. y e. x /\ ( z e. x -> ( ( u e. z /\
        u e. y ) <-> u = v ) ) ) ) ) $=
      ( wel weq wn wa wi wo wal wex 19.43 19.32v exbii 19.28v 3bitri 3bitr4ri
      wb 19.42v 19.37v 19.21v equcom imbi2i albii anbi2i elequ1 anbi12d cbveuvw
      weu eu8 bicomd equcoms eu6w 3bitr3i 3bitr2i orbi2i ) BAFZCBFDAFBDGHICDFIJ
      IZUSHZCAFZDCFZDBFZIZECFZEBFZIZEDGZJZIZJZIZKELZDMZCLUTVAVBVHVITZJZIZKELZDM
      ZCLBVOVTCUTVRELZKZDMUTDMZWADMZKZVTVOUTWADNVSWBDUTVREOPVOUTVMELZKZDMWCWFDM
      ZKWEVNWGDUTVMEOPUTWFDNWHWDWCVAVQELZIZDMVAWIDMZIZWDWHVAWIDUAWAWJDVAVQEQPWH
      VAVLELZIZDMVAWMDMZIWLWFWNDVAVLEQPVAWMDUAWOWKVAVBVPELZJZDMVBWPDMZJZWKWOVBW
      PDUBWIWQDVBVPEUCPWOVBVKELZJZDMVBWTDMZJWSWMXADVBVKEUCPVBWTDUBXBWRVBXBVEVJE
      LZIZDMVEVHDEGZJZELZIZDMZWRWTXDDVEVJEQPXHXDDXGXCVEXFVJEXEVIVHDEUDUEUFUGPVE
      DUKVHEUKXIWRVEVHDEXEVCVFVDVGDECUHDEBUHUIZUJVEVHDEXJULVHVEEDDVHVETDEXEVEVH
      XJUMUNUOUPUQUERSUGRSURRSUFP $.
  $}

  ${
    $d u v x $.  $d u v w y $.  $d u v w z $.
    $( Equivalence of Kurt Maes' Axiom of Choice ~ ackm and a shortened version
       with a biconditional.  Uses only Tarski's FOL axiom schemes.
       (Contributed by BTernaryTau, 26-Oct-2026.) $)
    ackmb $p |- ( A. x E. y A. z E. v A. u ( ( y e. x /\ ( z e. y ->
        ( ( v e. x /\ -. y = v ) /\ z e. v ) ) ) \/ ( -. y e. x /\ ( z e. x ->
        ( ( v e. z /\ v e. y ) /\ ( ( u e. z /\ u e. y ) -> u = v ) ) ) ) ) <->
        A. x E. y A. z E. v A. u ( ( y e. x /\ ( z e. y -> ( ( v e. x /\
        -. y = v ) /\ z e. v ) ) ) \/ ( -. y e. x /\ ( z e. x -> ( ( u e. z /\
        u e. y ) <-> u = v ) ) ) ) ) $=
      ( wel weq wn wa wi wo wal wex wb ackmblem albii ) BAFZCBFDAFBDGHICDFIJIZQ
      HZCAFZDCFDBFIECFEBFIZEDGZJIJIKELDMCLBMRSTUAUBNJIKELDMCLBMAABCDEOP $.
    $( $j usage 'ackmb' avoids 'ax-9' 'ax-10' 'ax-11' 'ax-12' 'ax-13' 'ax-ext'
       'ax-rep' 'ax-sep' 'ax-nul' 'ax-pow' 'ax-pr' 'ax-un' 'ax-reg' 'ax-inf'
       'ax-inf2' 'ax-ac' 'ax-ac2' 'df-clab' 'df-cleq' 'df-clel'; $)
  $}

  ${
    $d u v x y z $.
    $( Equivalence of the Axiom of Choice and a shortened version of Maes' AC
       (see ~ ackmb ).  Uses only Tarski's FOL axiom schemes.  (Contributed by
       BTernaryTau, 26-Oct-2026.) $)
    dfackmb $p |- ( CHOICE <-> A. x E. y A. z E. v A. u ( ( y e. x /\
        ( z e. y -> ( ( v e. x /\ -. y = v ) /\ z e. v ) ) ) \/ ( -. y e. x /\
        ( z e. x -> ( ( u e. z /\ u e. y ) <-> u = v ) ) ) ) ) $=
      ( wac wel weq wn wa wi wo wal wex wb dfackm ackmb bitri ) FBAGZCBGDAGBDHI
      JCDGJKJZSIZCAGZDCGDBGJECGEBGJZEDHZKJKJLEMDNCMBNAMTUAUBUCUDOKJLEMDNCMBNAMA
      BCDEPABCDEQR $.
  $}

  $( The Axiom of Choice implies that any set is numerable.  (Contributed by
     BTernaryTau, 3-Jul-2026.) $)
  acnum $p |- ( CHOICE -> ( A e. V -> A e. dom card ) ) $=
    ( wcel ccrd cdm wac cvv elex wceq dfac10 biimpi eleq2d imbitrrid ) ABCADEZC
    FAGCABHFNGAFNGIJKLM $.
  $( $j usage 'acnum' avoids 'ax-ac' 'ax-ac2'; $)

  ${
    $d A r s $.
    $( If a well-ordering of an infinite set exists, then a well-ordering
       equinumerous to the set exists.  (Contributed by BTernaryTau,
       31-Jul-2026.) $)
    weexenwe $p |- ( ( E. r r We A /\ _om ~<_ A ) ->
        E. s ( s C_ ( A X. A ) /\ s We A /\ s ~~ A ) ) $=
      ( cv wwe wex com cdom wbr wa cxp wss cen w3a ccrd cdm wcel wi ween cvv
      cin inss2 weinxp biimpi 3ad2ant3 reldom brrelex2i ssdomg mpisyl infxpidm2
      xpexd domentr syl2an2 3adant3 wor weso sylbi inex1 soinfdom mp3an2 ancoms
      sylan 3adant1 sbth syl2anc wceq sseq1 weeq1 breq1 3anbi123d spcev mp3an2i
      vex 3expia exlimdv sylanbr adantrd pm2.43i ) ACDZEZCFZGAHIZJZBDZAAKZLZAWD
      EZWDAMIZNZBFZWCWAWJWBWAAOPQZWBWAWJRACSWKWBJVTWJCWKWBVTWJVSWEUAZWELZWKWBVT
      NZAWLEZWLAMIZWJVSWEUBZVTWKWOWBVTWOAVSUCZUDUEWNWLAHIZAWLHIZWPWKWBWSVTWBWLW
      EHIZWKWEAMIWSWBWETQWMXAWBAATTGAHUFUGZXBUKWQWLWETUHUIAUJWLWEAULUMUNWBVTWTW
      KVTWBWTVTAWLUOZWBWTVTWOXCWRAWLUPUQXCWLTQWBWTVSWECVMURZAWLTUSUTVBVAVCWLAVD
      VEWIWMWOWPNBWLXDWDWLVFWFWMWGWOWHWPWDWLWEVGAWDWLVHWDWLAMVIVJVKVLVNVOVPVQVR
      $.
  $}

  $( Equivalence between two infiniteness criteria for numerable sets.
     (Contributed by BTernaryTau, 15-Jul-2026.) $)
  infinfnum $p |- ( A e. dom card -> ( -. A e. Fin <-> _om ~<_ A ) ) $=
    ( ccrd cdm wcel com cdom wbr cfin4 isfin4-2 con2bid cfin7 cfin5 cfin6 fin45
    wn cfn fin56 fin67 3syl fin71num imbitrid cfin2 cfin3 impbid1 notbid bitr2d
    fin12 fin23 fin34 ) ABCZDZEAFGZAHDZOAPDZOUKUMULAUJIJUKUMUNUKUMUNUMAKDZUKUNU
    MALDAMDUOANAQARSATUAUNAUBDAUCDUMAUGAUHAUISUDUEUF $.
  $( $j usage 'infinfnum' avoids 'ax-ac' 'ax-ac2'; $)

  ${
    $d x y $.
    $( The Axiom of Choice implies that the cardinalities of the layers of the
       cumulative hierarchy form a proper class.  (Contributed by BTernaryTau,
       2-Jul-2026.) $)
    rncardr1prc $p |- ( CHOICE -> -. ran ( card o. R1 ) e. _V ) $=
      ( vx vy wac ccrd cr1 ccom crn cvv wcel con0 onprc wf1 wfn cdm wceq dfac10
      wf wi wfun cv cen wbr crab cint df-card funmpt2 df-fn mpbiran sylbb2 r111
      f1imfi fnfco sylancl dffn3 sylib wsmo smobeth smo11 mpan2 f1dmex ex 3syl
      mtoi ) CDEFZGZHIZJHIZKCJVEVDQZJVEVDLZVFVGRCVDJMZVHCDHMZJHEQVJCDNHOZVKPVKD
      SVLAHBTATUAUBBJUCUDDABUEUFDHUGUHUIJHEUJUKHJDEULUMJVDUNUOVHVDUPVIUQJVEVDUR
      USVIVFVGJVEHVDUTVAVBVC $.
    $( $j usage 'rncardr1prc' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d v w $.  $d A s $.  $d s y $.  $d B y z $.  $d B s x $.  $d r s x $.
    acwer1prclem.1 $e |- W = { r | E. x e. On
        ( r C_ ( ( R1 ` x ) X. ( R1 ` x ) ) /\ r We ( R1 ` x ) ) } $.
    $( Lemma for ~ acwer1prc .  (Contributed by BTernaryTau, 31-Jul-2026.) $)
    acwer1prclem $p |- ( ( CHOICE /\ _om ~<_ A /\ ( card ` ( R1 ` B ) ) = A )
        -> E. s ( ( card ` s ) e. ( card " W ) /\ ( card ` s ) = A ) ) $=
      ( vy wac com wbr cr1 ccrd wceq cv wwe wcel wa con0 c0 vz cdom cfv w3a cxp
      vw vv wss wex cima simp1 breq2 biimpar cdm cvv fvex acnum mpi cen cardid2
      domentr sylan2 expcom syl5 ancomsd 3impib wal dfac8 weeq2 exbidv weexenwe
      spcv sylbi sylan carden2b 3anim3i eximi syl syl2anc wi wrex fveq2 sqxpeqd
      df-3an sseq2d eqidd weeq12d anbi12d rspcev wn 0elon r1fnon eleq2i sylnbir
      fndmi ndmfv r10 eqtr4di biimpa sylancr pm2.61ian vex sseq1 rexbidv sylibr
      weeq1 elab2 wfun cab cardf2 ffun ax-mp funfvima mpan syli im2anan9 sylani
      wf eqtr biimtrid eximdv 3adant2 mpd ) IJBUBKZCLUCZMUCZBNZUDZEOZYEYEUEZUHZ
      YEYIPZYIMUCZYFNZUDZEUIZYMMDUJQZYMBNZRZEUIZYHIJYEUBKZYPIYDYGUKIYDYGUUAIYGY
      DUUAYGYDRJYFUBKZIUUAYGUUBYDYFBJUBULUMUUBIUUAIUUBYEMUNZQZUUAIYEUOQUUDCLUPZ
      YEUOUQURUUDUUBYFYEUSKUUAYEUTJYFYEVAVBVBVCVDVEVFIUUARYKYLYIYEUSKZUDZEUIZYP
      IYEHOZPZHUIZUUAUUHIUAOZUUIPZHUIZUAVGUUKUAHVHUUNUUKUAYEUUEUULYENUUMUUJHUUL
      YEUUIVIVJVLVMYEEHVKVNUUGYOEUUFYNYKYLYIYEVOVPVQVRVSIYGYPYTVTYDIYGRZYOYSEYO
      YKYLRZYNRUUOYSYKYLYNWDUUPUUOYIDQZYNYSUUPYIAOZLUCZUUSUEZUHZUUSYIPZRZASWAZU
      UQCSQZUUPUVDUVCUUPACSUURCNZUVAYKUVBYLUVFUUTYJYIUVFUUSYEUURCLWBZWCWEUVFUUS
      YEYIYIUVFYIWFUVGWGWHWIUVEWJZUUPRTSQYITLUCZUVIUEZUHZUVIYIPZRZUVDWKUVHUUPUV
      MUVHYKUVKYLUVLUVHYJUVJYIUVHYEUVIUVHYETUVIUVECLUNZQYETNUVNSCSLWLWOWMCLWPWN
      WQWRZWCWEUVHYEUVIYIYIUVHYIWFUVOWGWHWSUVCUVMATSUURTNZUVAUVKUVBUVLUVPUUTUVJ
      YIUVPUUSUVIUURTLWBZWCWEUVPUUSUVIYIYIUVPYIWFUVQWGWHWIWTXAFOZUUTUHZUUSUVRPZ
      RZASWAUVDFYIDEXBUVRYINZUWAUVCASUWBUVSUVAUVTUVBUVRYIUUTXCUUSUVRYIXFWHXDGXG
      XEIUUQYQYGYNYRUUQIYIUUCQZYQYIDUQMXHZUWCUUQYQVTUFOUGOUSKUFSWAUGXIZSMXRUWDU
      GUFXJUWESMXKXLDYIMXMXNXOYNYGYRYMYFBXSVCXPXQXTYAYBYC $.
  $}

  ${
    $d u v $.  $d w y z $.  $d s x z $.  $d r s x $.  $d W s y z $.
    acwer1prc.1 $e |- W = { r | E. x e. On
        ( r C_ ( ( R1 ` x ) X. ( R1 ` x ) ) /\ r We ( R1 ` x ) ) } $.
    $( The class of all well-orderings of the stages of the cumulative
       hierarchy is a proper class.  (Contributed by BTernaryTau,
       31-Jul-2026.) $)
    acwer1prc $p |- ( CHOICE -> -. W e. _V ) $=
      ( vy vz vs vw wac cvv wcel ccrd cr1 com cv cfv wceq con0 wrex syl vv ccom
      vu crn cdif rncardr1prc wb omex difex2 ax-mp sylnib cres cima wss wa cdom
      wbr wex w3a simpl cfn eldifn eldifi imassrn sseli cen cab cardf2 frn 3syl
      wn wf onfin mtbird cdm vex acnum mpi infinfnum imbitrid wfun ffun fvelima
      imp mpan wfn r1fnon fnfun elrnrexdm mp2b fndmi rexeqi sylib rexex fveqeq2
      wi biimpcd eximdv mpan9 rexlimiva adantl 3jca acwer1prclem 3expia exlimdv
      3impia eleq1 biimpac exlimiv ex ssrdv rnco2 difeq1i resima 3sstr4g dfac10
      wfo df-fn mpbiran sylbb2 dffn2 ssv sylancl fimadmfo focdmex syl5com ssexg
      fssres syl6an mtod ) IBJKZLMUBUDZNUEZJKZIYLJKZYNUFNJKYOYNUGUHYLNJUIUJUKIY
      MLBULZBUMZUNYKYQJKZYNILMUDZUMZNUEZLBUMZYMYQIEUUAUUBIEOZUUAKZUUCUUBKZIUUDU
      OZINUUCUPUQZFOZMPZLPUUCQZFURZUSGOLPZUUBKZUULUUCQZUOZGURZUUEUUFIUUGUUKIUUD
      UTIUUDUUGUUDUUCVAKZVKZIUUGUUDUUQUUCNKZUUCYTNVBUUDUUCRKZUUQUUSUGUUDUUCYTKZ
      UUCLUDZKUUTUUCYTNVCZYTUVBUUCLYSVDVEUVBRUUCUAOUCOVFUQUARSUCVGZRLVLZUVBRUNU
      CUAVHZUVDRLVIUJVEVJUUCVMTVNIUUCLVOZKZUURUUGUGIUUCJKUVHEVPUUCJVQVRUUCVSTVT
      WDUUDUUKIUUDUVAHOZLPUUCQZHYSSZUUKUVCLWAZUVAUVKUVEUVLUVFUVDRLWBUJZHUUCYSLW
      CWEUVJUUKHYSUVIYSKZUVIUUIQZFURZUVJUUKUVNUVOFRSZUVPUVNUVOFMVOZSZUVQMRWFMWA
      UVNUVSWPWGRMWHFMUVIWIWJUVOFUVRRRMWGWKWLWMUVOFRWNTUVJUVOUUJFUVOUVJUUJUVIUU
      IUUCLWOWQWRWSWTVJXAXBIUUGUUKUUPIUUGUOUUJUUPFIUUGUUJUUPAUUCUUHBGCDXCXDXEXF
      UUOUUEGUUNUUMUUEUULUUCUUBXGXHXIVJXJXKYLYTNLMXLXMLBXNXOIBYQYPXQZYKYRIBJYPV
      LZUVTIJJLVLZBJUNUWAILJWFZUWBIUVGJQZUWCXPUWCUVLUWDUVMLJXRXSXTJLYAWMBYBJJBL
      YHYCBJYPYDTBYQJYPYEYFYMYQJYGYIYJ $.
  $}

  ${
    $d u v w x y z $.
    $( Derive a shortened version of Maes' AC (see ~ ackmb ) .  Uses only
       Tarski's FOL axiom schemes and ~ ax-ac2 .  (Contributed by BTernaryTau,
       26-Oct-2026.) $)
    axac2b $p |- E. y A. z E. v A. u ( ( y e. x /\ ( z e. y ->
        ( ( v e. x /\ -. y = v ) /\ z e. v ) ) ) \/
        ( -. y e. x /\ ( z e. x -> ( ( u e. z /\ u e. y ) <-> u = v ) ) ) ) $=
      ( wel weq wn wa wi wo wal wex wb ax-ac2 ackmblem mpbi ) BAFZCBFDAFBDGHICD
      FIJIZRHZCAFZDCFDBFIECFEBFIZEDGZJIJIKELDMCLBMSTUAUBUCNJIKELDMCLBMABCDEOABC
      DEPQ $.
    $( $j usage 'axac2b' avoids 'ax-9' 'ax-10' 'ax-11' 'ax-12' 'ax-13' 'ax-ext'
       'ax-rep' 'ax-sep' 'ax-nul' 'ax-pow' 'ax-pr' 'ax-un' 'ax-reg' 'ax-inf'
       'ax-inf2' 'ax-ac' 'df-clab' 'df-cleq' 'df-clel'; $)
  $}

  ${
    $d t u v x y z $.  $d t u v w x z $.
    $( Kurt Maes' Axiom of Choice expressed using abbreviations.  The
       penultimate step shows the logical equivalence to ~ ax-ac2 .
       (Contributed by BTernaryTau, 4-Nov-2026.)
       (Proof modification is discouraged.) $)
    zfac2 $p |- ( E. y e. x y C_ U. ( x \ { y } ) \/
        E. w ( w e/ x /\ A. z e. x E. v ( z i^i w ) = { v } ) ) $=
      ( vu vt wel cv wn wa wi wo wal wex exbii bitri albii 19.28v anbi12d 19.43
      wceq weq csn cdif cuni wss wrex wnel cin wral ax-ac2 19.32v orbi1i bitr4i
      19.3v wb pm3.24 19.42v simplbi exlimiv simpl spsv mto 19.33b ax-mp df-rex
      anim12i wne ssunidifsn df-ral 19.37v 3ancomb df-3an 3anass 3bitr3i anbi2i
      w3a anbi1i bitr3i imbi2i 3bitri elequ1 notbid elequ2 anbi2d imbi1d imbi2d
      nesym 3bitr4ri albidv exbidv cbvexvw df-nel 19.21v wcel weu elin eusn eu8
      eubii anbi12i equcom a1i imbi12d 3bitr4i orbi12i mpbi ) BAHZCBHZEAHZBIZEI
      ZUBJZKZCEHZKZLZKZXIJZCAHZECHZEBHZKZFCHZFBHZKZFEUCZLZKZLZKZMFNZEOZCNZBOZXL
      AIZXLUDUEUFUGZBYQUHZDIZYQUIZCIZYTUJZXMUDUBEOZCYQUKZKZDOZMZABCEFULXSFNZEOZ
      CNZYLFNZEOZCNZMZBOUUKBOZUUNBOZMYPUUHUUKUUNBUAYOUUOBYOUUJUUMMZCNZUUOYNUURC
      YNUUIUULMZEOUURYMUUTEYMXSUULMUUTXSYLFUMUUIXSUULXSFUPUNUOPUUIUULEUAQRUUJCO
      ZUUMCOZKZJUUSUUOUQUVCXIXTKXIURUVAXIUVBXTUUJXICUUJXIXRFNZEOZUUJXIUVDKZEOXI
      UVEKZUUIUVFEXIXRFSPXIUVDEUSQZUTVAUUMXTCUULXTEYLXTFXTYKVBVCVAVAVHVDUUJUUMC
      VEVFQPYSUUPUUGUUQYSXIYRKZBOUUPYRBYQVGUVIUUKBUVGCNXIUVECNZKUUKUVIXIUVECSUU
      JUVGCUVHRYRUVJXIYRXPXMXLVIZKZEYQUHZCXLUKXJUVMLZCNUVJCEXLYQXLVJUVMCXLVKUVN
      UVECXREOXJXQEOZLUVEUVNXJXQEVLUVDXREXRFUPPUVMUVOXJUVMXKUVLKZEOUVOUVLEYQVGU
      VPXQEUVPXKUVKKZXPKZXQXKUVKXPVRXKXPUVKVRUVRUVPXKUVKXPVMXKUVKXPVNXKXPUVKVOV
      PUVQXOXPUVKXNXKXMXLWIVQVSVTPQWAWJRWBVQWJPQDAHZJZYAYBEDHZKZYEFDHZKZEFUCZLZ
      KZLZKZFNZEOZCNZDOGAHZJZYAYBEGHZKZYEFGHZKZUWELZKZLZKZFNZEOZCNZGOUUGUUQUWLU
      XEDGDGUCZUWKUXDCUXFUWJUXCEUXFUWIUXBFUXFUVTUWNUWHUXAUXFUVSUWMDGAWCWDUXFUWG
      UWTYAUXFUWBUWPUWFUWSUXFUWAUWOYBDGEWEWFUXFUWDUWRUWEUXFUWCUWQYEDGFWEWFWGTWH
      TWKWLWKWMUUFUWLDUVTUWHFNZEOZKZCNUVTUXHCNZKUWLUUFUVTUXHCSUWKUXICUWKUVTUXGK
      ZEOUXIUWJUXKEUVTUWHFSPUVTUXGEUSQRUUAUVTUUEUXJYTYQWNUUEYAUUDLZCNUXJUUDCYQV
      KUXLUXHCYAUWGFNZLZEOYAUXMEOZLUXHUXLYAUXMEVLUXGUXNEYAUWGFWOPUUDUXOYAUUDUWB
      UWFFNKZEOZUXOXMUUCWPZEWQUWBEWQUUDUXQUXRUWBEXMUUBYTWRXAEUUCWSUWBUWDEFUWEYB
      YEUWAUWCEFCWCEFDWCTWTVPUXMUXPEUWBUWFFSPUOWAWJRQXBWJPUUNUXEBGBGUCZUUMUXDCU
      XSUULUXCEUXSYLUXBFUXSXTUWNYKUXAUXSXIUWMBGAWCWDUXSYJUWTYAUXSYDUWPYIUWSUXSY
      CUWOYBBGEWEWFUXSYGUWRYHUWEUXSYFUWQYEBGFWEWFYHUWEUQUXSFEXCXDXETWHTWKWLWKWM
      XFXGXFXH $.
    $( $j usage 'zfac2' avoids 'ax-10' 'ax-11' 'ax-12' 'ax-13' 'ax-rep'
       'ax-sep' 'ax-nul' 'ax-pow' 'ax-pr' 'ax-un' 'ax-reg' 'ax-inf' 'ax-inf2'
       'ax-ac'; $)
  $}

  ${
    $d A w $.  $d v x y z $.  $d v w x z $.  $d A v y z $.
    $( Kurt Maes' Axiom of Choice with class variables expressed using
       abbreviations.  (Contributed by BTernaryTau, 4-Nov-2026.) $)
    zfac2cl $p |- ( A e. V -> ( E. y e. A y C_ U. ( A \ { y } ) \/
        E. w ( w e/ A /\ A. z e. A E. x ( z i^i w ) = { x } ) ) ) $=
      ( vv cv csn cdif cuni wss wrex wnel cin wceq wex wral wa wo difeq1 unieqd
      sseq2d rexeqbi1dv neleq2 raleq anbi12d exbidv orbi12d zfac2 vtoclg ) BHZG
      HZULIZJZKZLZBUMMZDHZUMNZCHUSOAHIPAQZCUMRZSZDQZTULEUNJZKZLZBEMZUSENZVACERZ
      SZDQZTGEFUMEPZURVHVDVLUQVGBUMEVMUPVFULVMUOVEUMEUNUAUBUCUDVMVCVKDVMUTVIVBV
      JUMEUSUEVACUMEUFUGUHUIGBCDAUJUK $.
    $( $j usage 'zfac2cl' avoids 'ax-10' 'ax-11' 'ax-12' 'ax-13' 'ax-rep'
       'ax-sep' 'ax-nul' 'ax-pow' 'ax-pr' 'ax-un' 'ax-reg' 'ax-inf' 'ax-inf2'
       'ax-ac'; $)
  $}


$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Ordinals 5 through 9
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  $c 5o $.  $( The ordinal number 5 $)
  $c 6o $.  $( The ordinal number 6 $)
  $c 7o $.  $( The ordinal number 7 $)
  $c 8o $.  $( The ordinal number 8 $)
  $c 9o $.  $( The ordinal number 9 $)

  $( Extend the definition of a class to include the ordinal number 5. $)
  c5o $a class 5o $.

  $( Extend the definition of a class to include the ordinal number 6. $)
  c6o $a class 6o $.

  $( Extend the definition of a class to include the ordinal number 7. $)
  c7o $a class 7o $.

  $( Extend the definition of a class to include the ordinal number 8. $)
  c8o $a class 8o $.

  $( Extend the definition of a class to include the ordinal number 9. $)
  c9o $a class 9o $.

  $( Define the ordinal number 5.  (Contributed by BTernaryTau, 2-Sep-2026.) $)
  df-5o $a |- 5o = suc 4o $.

  $( Define the ordinal number 6.  (Contributed by BTernaryTau, 2-Sep-2026.) $)
  df-6o $a |- 6o = suc 5o $.

  $( Define the ordinal number 7.  (Contributed by BTernaryTau, 2-Sep-2026.) $)
  df-7o $a |- 7o = suc 6o $.

  $( Define the ordinal number 8.  (Contributed by BTernaryTau, 2-Sep-2026.) $)
  df-8o $a |- 8o = suc 7o $.

  $( Define the ordinal number 9.  (Contributed by BTernaryTau, 2-Sep-2026.) $)
  df-9o $a |- 9o = suc 8o $.

  $( Ordinal 5 is an ordinal number.  (Contributed by BTernaryTau,
     4-Sep-2026.) $)
  5on $p |- 5o e. On $=
    ( c5o c4o csuc con0 df-5o 4on onsuci eqeltri ) ABCDEBFGH $.

  $( Ordinal 6 is an ordinal number.  (Contributed by BTernaryTau,
     4-Sep-2026.) $)
  6on $p |- 6o e. On $=
    ( c6o c5o csuc con0 df-6o 5on onsuci eqeltri ) ABCDEBFGH $.

  $( Ordinal 7 is an ordinal number.  (Contributed by BTernaryTau,
     4-Sep-2026.) $)
  7on $p |- 7o e. On $=
    ( c7o c6o csuc con0 df-7o 6on onsuci eqeltri ) ABCDEBFGH $.

  $( Ordinal 8 is an ordinal number.  (Contributed by BTernaryTau,
     4-Sep-2026.) $)
  8on $p |- 8o e. On $=
    ( c8o c7o csuc con0 df-8o 7on onsuci eqeltri ) ABCDEBFGH $.

  $( Ordinal 9 is an ordinal number.  (Contributed by BTernaryTau,
     4-Sep-2026.) $)
  9on $p |- 9o e. On $=
    ( c9o c8o csuc con0 df-9o 8on onsuci eqeltri ) ABCDEBFGH $.

  $( The ordinal 5 is a natural number.  (Contributed by BTernaryTau,
     4-Sep-2026.) $)
  5onn $p |- 5o e. _om $=
    ( c5o c4o csuc com df-5o wcel 4onn peano2 ax-mp eqeltri ) ABCZDEBDFKDFGBHIJ
    $.

  $( The ordinal 6 is a natural number.  (Contributed by BTernaryTau,
     4-Sep-2026.) $)
  6onn $p |- 6o e. _om $=
    ( c6o c5o csuc com df-6o wcel 5onn peano2 ax-mp eqeltri ) ABCZDEBDFKDFGBHIJ
    $.

  $( The ordinal 7 is a natural number.  (Contributed by BTernaryTau,
     4-Sep-2026.) $)
  7onn $p |- 7o e. _om $=
    ( c7o c6o csuc com df-7o wcel 6onn peano2 ax-mp eqeltri ) ABCZDEBDFKDFGBHIJ
    $.

  $( The ordinal 8 is a natural number.  (Contributed by BTernaryTau,
     4-Sep-2026.) $)
  8onn $p |- 8o e. _om $=
    ( c8o c7o csuc com df-8o wcel 7onn peano2 ax-mp eqeltri ) ABCZDEBDFKDFGBHIJ
    $.

  $( The ordinal 9 is a natural number.  (Contributed by BTernaryTau,
     4-Sep-2026.) $)
  9onn $p |- 9o e. _om $=
    ( c9o c8o csuc com df-9o wcel 8onn peano2 ax-mp eqeltri ) ABCZDEBDFKDFGBHIJ
    $.

  $( Ordinal 8 is less than ordinal 9.  (Contributed by BTernaryTau,
     17-Oct-2026.) $)
  8olt9o $p |- 8o e. 9o $=
    ( c8o csuc c9o con0 wcel 8on sucidg ax-mp df-9o eleqtrri ) AABZCADEAKEFADGH
    IJ $.

  $( Ordinal 7 is less than ordinal 9.  (Contributed by BTernaryTau,
     17-Oct-2026.) $)
  7olt9o $p |- 7o e. 9o $=
    ( c7o c8o wcel c9o csuc con0 sucidg ax-mp df-8o eleqtrri 8olt9o wa wi ontr1
    7on 9on mp2an ) ABCZBDCZADCZAAEZBAFCAUACOAFGHIJKDFCRSLTMPABDNHQ $.

  $( Ordinal 6 is less than ordinal 9.  (Contributed by BTernaryTau,
     17-Oct-2026.) $)
  6olt9o $p |- 6o e. 9o $=
    ( c6o c7o wcel c9o csuc con0 sucidg ax-mp df-7o eleqtrri 7olt9o wa wi ontr1
    6on 9on mp2an ) ABCZBDCZADCZAAEZBAFCAUACOAFGHIJKDFCRSLTMPABDNHQ $.

  $( Ordinal 5 is less than ordinal 9.  (Contributed by BTernaryTau,
     17-Oct-2026.) $)
  5olt9o $p |- 5o e. 9o $=
    ( c5o c6o wcel c9o csuc con0 sucidg ax-mp df-6o eleqtrri 6olt9o wa wi ontr1
    5on 9on mp2an ) ABCZBDCZADCZAAEZBAFCAUACOAFGHIJKDFCRSLTMPABDNHQ $.

  $( Ordinal 4 is less than ordinal 9.  (Contributed by BTernaryTau,
     17-Oct-2026.) $)
  4olt9o $p |- 4o e. 9o $=
    ( c4o c5o wcel c9o csuc con0 sucidg ax-mp df-5o eleqtrri 5olt9o wa wi ontr1
    4on 9on mp2an ) ABCZBDCZADCZAAEZBAFCAUACOAFGHIJKDFCRSLTMPABDNHQ $.

  $( Ordinal 3 is less than ordinal 9.  (Contributed by BTernaryTau,
     17-Oct-2026.) $)
  3olt9o $p |- 3o e. 9o $=
    ( c3o c4o wcel c9o csuc con0 sucidg ax-mp df-4o eleqtrri 4olt9o wa wi ontr1
    3on 9on mp2an ) ABCZBDCZADCZAAEZBAFCAUACOAFGHIJKDFCRSLTMPABDNHQ $.

  $( Ordinal 2 is less than ordinal 9.  (Contributed by BTernaryTau,
     17-Oct-2026.) $)
  2olt9o $p |- 2o e. 9o $=
    ( c2o c3o wcel c9o csuc con0 sucidg ax-mp df-3o eleqtrri 3olt9o wa wi ontr1
    2on 9on mp2an ) ABCZBDCZADCZAAEZBAFCAUACOAFGHIJKDFCRSLTMPABDNHQ $.

  $( Ordinal 1 is less than ordinal 9.  (Contributed by BTernaryTau,
     17-Oct-2026.) $)
  1olt9o $p |- 1o e. 9o $=
    ( c1o c2o wcel c9o csuc con0 sucidg ax-mp df-2o eleqtrri 2olt9o wa wi ontr1
    1on 9on mp2an ) ABCZBDCZADCZAAEZBAFCAUACOAFGHIJKDFCRSLTMPABDNHQ $.

  $( Ordinal 0 is less than ordinal 9.  (Contributed by BTernaryTau,
     24-Nov-2026.) $)
  0lt9o $p |- (/) e. 9o $=
    ( c0 c9o wcel wne c8o csuc df-9o nsuceq0 eqnetri wb 9on on0eln0 ax-mp mpbir
    con0 ) ABCZBADZBEFAGEHIBOCPQJKBLMN $.


$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Finitism
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d A n x $.
    $( Any proper class is literally infinite, in the sense that it contains
       subsets of arbitrarily large finite cardinality.  This proof holds
       regardless of whether the Axiom of Infinity is accepted or negated.
       (Contributed by BTernaryTau, 22-Jun-2025.) $)
    prcinf $p |- ( -. A e. _V -> A. n e. _om E. x ( x C_ A /\ x ~~ n ) ) $=
      ( cfn wcel cvv cv wss cen wbr wa wex com wral elex isinf nsyl5 ) BDEBFEAG
      ZBHRCGIJKALCMNBDOABCPQ $.
    $( $j usage 'prcinf' avoids 'ax-pow' 'ax-rep' 'ax-inf' 'ax-inf2'; $)
  $}

  ${
    $d ph u v $.  $d u v w x y z $.
    $( If all sets are finite, then the Axiom of Replacement becomes redundant.
       (Contributed by BTernaryTau, 12-Sep-2024.) $)
    fineqvrep $p |- ( Fin = _V -> ( A. w E. y A. z ( A. y ph -> z = y ) ->
        E. y A. z ( z e. y <-> E. w ( w e. x /\ A. y ph ) ) ) ) $=
      ( vu vv wal weq wex cfn cvv wel wa cv wcel cop nfv nfel2 nfan wi wb copab
      wceq wfun wmo funopab nfa1 mof albii bitr2i cima vex eleq2w2 mpbiri imafi
      sylan2 elexd nfopab nfex issetf eqabb exbii opabidw anbi2i bibi2i 3bitrri
      cab nfab dfima3 nfopab2 nfopab1 elequ1 opeq1 eleq1d anbi12d cbvexv1 opeq2
      anbi2d exbidv bitrid cbvabw eqtri eleq1i bitr4i sylibr sylanb expcom ) AC
      HZDCIUADHCJZEHZKLUDZDCMZEBMZWINZEJZUBZDHZCJZWKWIEDUCZUEZWLWSXAWIDUFZEHWKW
      IEDUGXBWJEWIDCACUHZUIUJUKXAWLNZWTBOZULZLPZWSXDXFKWLXAXEKPZXFKPWLXHXELPBUM
      BKLUNUOWTXEUPUQURWSWNEOZDOZQZWTPZNZEJZDVHZLPZXGXPCOZXOUDZCJWMXNUBZDHZCJWS
      CXOXNCDXMCEWNXLCWNCRCXKWTWIEDCXCUSSTUTVIVAXRXTCXNDXQVBVCXTWRCXSWQDXNWPWMX
      MWOEXLWIWNWIEDVDVEVCVFUJVCVGXFXOLXFFBMZFOZGOZQZWTPZNZFJZGVHXOFGWTXEVJYGXN
      GDYFDFYAYEDYADRDYDWTWIEDVKSTUTXNGRYGWNXIYCQZWTPZNZEJGDIZXNYFYJFEYAYEEYAER
      EYDWTWIEDVLSTYJFRFEIZYAWNYEYIFEBVMYLYDYHWTYBXIYCVNVOVPVQYKYJXMEYKYIXLWNYK
      YHXKWTYCXJXIVRVOVSVTWAWBWCWDWEWFWGWH $.
    $( $j usage 'fineqvrep' avoids 'ax-pow' 'ax-rep' 'ax-inf' 'ax-inf2'; $)
  $}

  ${
    $d w x z $.  $d v x y z $.
    $( If all sets are finite, then the Axiom of Power Sets becomes redundant.
       (Contributed by BTernaryTau, 12-Sep-2024.) $)
    fineqvpow $p |- ( Fin = _V ->
        E. y A. z ( A. w ( w e. z -> w e. x ) -> z e. y ) ) $=
      ( vv cfn cvv wceq cv wss wel wi wal wex wb cab wcel syl exbii sylib df-pw
      cpw vex eleq2w2 bitr3di mpbii elexd eqeltrrid elisset sseq1 eqabbw biimpr
      pwfi alimi eximi df-ss imbi1i albii ) FGHZCIZAIZJZCBKZLZCMZBNZDCKDAKLDMZV
      CLZCMZBNUSVCVBOZCMZBNZVFUSBIZEIZVAJZEPZHZBNZVLUSVPGQVRUSVPVAUBZGEVAUAUSVS
      FUSVAGQZVSFQZAUCUSVAFQVTWAAFGUDVAUMUEUFUGUHBVPGUIRVQVKBVOVBECVMVNUTVAUJUK
      STVKVEBVJVDCVCVBULUNUORVEVIBVDVHCVBVGVCDUTVAUPUQURST $.
    $( $j usage 'fineqvpow' avoids 'ax-pow' 'ax-rep' 'ax-inf' 'ax-inf2'; $)
  $}

  ${
    $d x y z $.  $d f w x $.  $d f g u v y z $.
    $( If all sets are finite, then the Axiom of Choice becomes redundant.  For
       a shorter proof using ~ ax-rep and ~ ax-pow , see ~ fineqvacALT .
       (Contributed by BTernaryTau, 21-Sep-2024.) $)
    fineqvac $p |- ( Fin = _V -> CHOICE ) $=
      ( vf vw vx vg vu vv cfn cvv wceq cv wss cdm wfn wa wex wcel c0 cun fneq2d
      anbi12d vy wal wac vex eleq2w2 mpbiri csn sseq2 dmeq exbidv weq ssid wfun
      vz fun0 funfn mpbi sseq1 fneq1 spcev mp2an wi cbvexvw ssun3 ad2antrr dmun
      0ex un0 eqtrdi eqtrid biimparc adantll syl2anc wne cop dmsnn0 elvv bitr3i
      uneq2 cxp anbi2i 19.42vv bitr4i 3ad2ant1 snssi ssequn2 sylib 3adant2 sneq
      w3a wb dmeqd dmsnop uneq2d 3ad2ant2 mpbird 3expia 3adant1 syl6an wn unss1
      adantl adantr eqsstrrd simpl eqid simpr fnunop 3ad2ant3 sylibrd snex unex
      a1i pm2.61d 3expa exlimivv sylbi pm2.61dane exlimiv findcard2 syl alrimiv
      ex df-ac sylibr ) GHIZAJZBJZKZYGYHLZMZNZAOZBUBUCYFYMBYFYHGPZYMYFYNYHHPBUD
      BGHUEUFYGCJZKZYGYOLZMZNZAOYGQKZYGQLZMZNZAOZYGUAJZKZYGUUELZMZNZAOZYGUUEUNJ
      ZUGZRZKZYGUUMLZMZNZAOZYMCUAUNYHYOQIZYSUUCAUUSYPYTYRUUBYOQYGUHUUSYQUUAYGYO
      QUISTUJCUAUKZYSUUIAUUTYPUUFYRUUHYOUUEYGUHUUTYQUUGYGYOUUEUISTUJYOUUMIZYSUU
      QAUVAYPUUNYRUUPYOUUMYGUHUVAYQUUOYGYOUUMUISTUJCBUKZYSYLAUVBYPYIYRYKYOYHYGU
      HUVBYQYJYGYOYHUISTUJQQKZQUUAMZUUDQULQUMUVDUOQUPUQUUCUVCUVDNAQVGYGQIYTUVCU
      UBUVDYGQQURUUAYGQUSTUTVAUUJUURVBUUEGPUUJDJZUUEKZUVEUUGMZNZDOUURUUIUVHADAD
      UKZUUFUVFUUHUVGYGUVEUUEURUUGYGUVEUSTVCUVHUURDUVHUURUULLZQUVHUVJQIZNUVEUUM
      KZUVEUUOMZUURUVFUVLUVGUVKUVEUUEUULVDZVEUVGUVKUVMUVFUVKUVMUVGUVKUUOUUGUVEU
      VKUUOUUGUVJRZUUGUUEUULVFZUVKUVOUUGQRUUGUVJQUUGVSUUGVHVIVJSVKVLUUQUVLUVMNA
      UVEDUDZUVIUUNUVLUUPUVMYGUVEUUMURUUOYGUVEUSTUTZVMUVHUVJQVNZNZUVHUUKEJZFJZV
      OZIZNZFOEOZUURUVTUVHUWDFOEOZNUWFUVSUWGUVHUVSUUKHHVTPUWGUUKVPEFUUKVQVRWAUV
      HUWDEFWBWCUWEUUREFUVFUVGUWDUURUVFUVGUWDWJZUWAUUGPZUURUWHUVLUWIUVMUURUVFUV
      GUVLUWDUVNWDUVGUWDUWIUVMVBUVFUVGUWDUWIUVMUVGUWDUWIWJUVMUVEUUGUWAUGZRZMZUV
      GUWIUWLUWDUWIUWLUVGUWIUWKUUGUVEUWIUWJUUGKUWKUUGIUWAUUGWEUWJUUGWFWGSVKWHUW
      DUVGUVMUWLWKUWIUWDUUOUWKUVEUWDUUOUVOUWKUVPUWDUVJUWJUUGUWDUVJUWCUGZLUWJUWD
      UULUWMUUKUWCWIZWLUWAUWBFUDZWMVIWNVJZSWOWPWQWRUVRWSUWHUVEUWMRZUUMKZUWIWTZU
      WQUUOMZUURUVFUWDUWRUVGUVFUWDNUWQUVEUULRZUUMUWDUXAUWQIUVFUWDUULUWMUVEUWNWN
      XBUVFUXAUUMKUWDUVEUUEUULXAXCXDWHUWHUWSUWQUWKMZUWTUVGUVFUWSUXBVBUWDUVGUWSU
      XBUVGUWSNZUUGUWKUVEUWQHHUWAUWBUWAHPUXCEUDXMUWBHPUXCUWOXMUVGUWSXEUWQXFUWKX
      FUVGUWSXGXHYCWOUWDUVFUWTUXBWKUVGUWDUUOUWKUWQUWPSXIXJUUQUWRUWTNAUWQUVEUWMU
      VQUWCXKXLYGUWQIUUNUWRUUPUWTYGUWQUUMURUUOYGUWQUSTUTWSXNXOXPXQXRXSXQXMXTYAY
      BBAYDYE $.
    $( $j usage 'fineqvac' avoids 'ax-pow' 'ax-rep' 'ax-inf' 'ax-inf2' 'ax-ac'
       'ax-ac2'; $)
  $}

  $( Shorter proof of ~ fineqvac using ~ ax-rep and ~ ax-pow .  (Contributed by
     BTernaryTau, 21-Sep-2024.)  (Proof modification is discouraged.)
     (New usage is discouraged.) $)
  fineqvacALT $p |- ( Fin = _V -> CHOICE ) $=
    ( vx cfn cvv wceq cdm wac wss ssv a1i finnum ssriv sseq1 mpbii eqssd dfac10
    ccrd cv sylibr ) BCDZPEZCDFSTCTCGSTHISBTGCTGABTAQJKBCTLMNOR $.
  $( $j usage 'fineqvacALT' avoids 'ax-inf' 'ax-inf2' 'ax-ac' 'ax-ac2'; $)

  $( If all sets are finite, then the class of all natural numbers equals the
     proper class of all ordinal numbers.  (Contributed by BTernaryTau,
     30-Dec-2025.) $)
  fineqvomon $p |- ( Fin = _V -> _om = On ) $=
    ( cfn cvv wceq com con0 cin onfin2 ineq2 inv1 eqtrdi eqtrid ) ABCZDEAFZEGLM
    EBFEABEHEIJK $.
  $( $j usage 'fineqvomon' avoids 'ax-pow' 'ax-rep' 'ax-inf' 'ax-inf2'; $)

  $( All sets are finite iff all ordinal sets are finite.  (Contributed by
     BTernaryTau, 25-Jan-2026.) $)
  fineqvomonb $p |- ( Fin = _V <-> _om = On ) $=
    ( cfn cvv wceq com con0 fineqvomon wcel wn onprc eleq1 mtbiri fineqv impbii
    sylib ) ABCZDECZFPDBGZHOPQEBGIDEBJKLNM $.
  $( $j usage 'fineqvomonb' avoids 'ax-inf' 'ax-inf2'; $)

  $( The class of all finite ordinals is a proper class iff all ordinal sets
     are finite.  (Contributed by BTernaryTau, 25-Jan-2026.) $)
  omprcomonb $p |- ( -. _om e. _V <-> _om = On ) $=
    ( com cvv wcel wn cfn wceq con0 fineqv fineqvomonb bitri ) ABCDEBFAGFHIJ $.
  $( $j usage 'omprcomonb' avoids 'ax-inf' 'ax-inf2'; $)

  ${
    $d x y z $.  $d A d w $.  $d B d w $.
    $( Lemma for ~ fineqvnttrclse .  (Contributed by BTernaryTau,
       12-Jan-2026.) $)
    fineqvnttrclselem1 $p |- ( B e. ( _om \ 1o ) ->
        U. { d e. On | ( A +o d ) = B } e. _om ) $=
      ( vw vx vy vz com c1o cdif wcel con0 cv coa wceq wa cfn syl wn c0 co crab
      cuni eldifi wss w3a eleq1 biimparc adantll 3adant2 nnarcl adantlr 3adant3
      wi wb mpbid simprd rabssdv nnon wreu oawordeu csn wex snfi mpbiri exlimiv
      reusn sylbi sylanl2 nnunifi syl2an2r oawordex sylan2 notbid biimpa ralnex
      wrex wral rabeq0 biimpri unieqd uni0 eqtrdi peano1 eqeltrdi sylbir expcom
      pm2.61dan simpl cvv csuc cmpt crdg df-oadd mpondm0 nsyl5 eldifsnneq df1o2
      cfv difeq2i eleq2s eqtr2 stoic1b syl2anr ralrimivw ex pm2.61d ) BHIJZKZAL
      KZACMZNUAZBOZCLUBZUCZHKZXIBHKZXJXPUNBHIUDXJXQXPXJXQPZABUEZXPXRXNHUEXSXNQK
      ZXPXRXMCLHXRXKLKZXMUFZAHKZXKHKZYBXLHKZYCYDPZXRXMYEYAXQXMYEXJXMYEXQXLBHUGU
      HUIUJXRYAYEYFUOZXMXJYAYGXQAXKUKULUMUPUQURXQXJBLKZXSXTBUSZXJYHPXSPXMCLUTZX
      TCABVAYJXNDMZVBZOZDVCXTXMCDLVGYMXTDYMXTYLQKYKVDXNYLQUGVEVFVHRVIXNVJVKXRXS
      SZPXMCLVQZSZXPXRYNYPXRXSYOXQXJYHXSYOUOYICABVLVMVNVOYPXMSZCLVRZXPXMCLVPYRX
      OTHYRXOTUCTYRXNTXNTOYRXMCLVSVTWAWBWCWDWEZWFRWHWGRXIXJSZXPXIYTPZYRXPUUAYQC
      LYTXLTOZBTOZSZYQXIXJYAPXJUUBXJYAWIEFFMGWJGMWKWLEMWMWSNAXKLLEFGWNWOWPUUDBH
      TVBZJXHBHTWQIUUEHWRWTXAXMUUBUUCXLBTXBXCXDXEYSRXFXG $.
    $( $j usage 'fineqvnttrclselem1' avoids 'ax-inf' 'ax-inf2'; $)
  $}

  ${
    $d B v $.  $d F d $.  $d N v $.  $d A d x $.  $d A d v $.  $d B d x $.
    fineqvnttrclselem2.1 $e |- F =
        ( v e. suc suc N |-> U. { d e. On | ( v +o d ) = B } ) $.
    $( Lemma for ~ fineqvnttrclse .  (Contributed by BTernaryTau,
       12-Jan-2026.) $)
    fineqvnttrclselem2 $p |- ( ( B e. ( _om \ 1o ) /\ N e. B /\
        A e. suc suc N ) -> ( A +o ( F ` A ) ) = B ) $=
      ( vx com wcel con0 coa co wceq cv wa cuni sylan wss syl c1o cdif csuc w3a
      crab eldifi ancoms 3adant3 oveq1 eqeq1d rabbidv unieqd fineqvnttrclselem1
      cfv elnn simp3 3ad2ant1 fvmptd3 syld3an2 wreu nnon onelon onsuc stoic3 wb
      simpl jca onsssuc mpbird word nnord ordsucss 3syl sstrd oawordeu syl21anc
      wi imp csn wex reusn unieq unisnv eqtrdi vsnid eleq2 mpbiri eqeltrd sylbi
      exlimiv oveq2 elrab sylib simprd ) CIUAUBJZECJZBEUCZUCZJZUDZBDUNZKJZBXALM
      ZCNZWTXABFOZLMZCNZFKUEZJXBXDPWTXAXHQZXHWOEIJZWPWSXAXINWOWPXJWSWOCIJZWPXJC
      IUAUFZWPXKXJECUOUGRUHWOXJWSUDABAOZXELMZCNZFKUEZQXIWRDIGXMBNZXPXHXQXOXGFKX
      QXNXFCXMBXELUIUJUKULWOXJWSUPWOXJXIIJWSBCFUMUQURUSWTXGFKUTZXIXHJZWTBKJZCKJ
      ZBCSXRWOWPWQKJZWSXTWOYAWPYBWOXKYAXLCVATZYAWPPEKJYBCEVBEVCTRZYBWRKJWSXTWQV
      CWRBVBRZVDWOWPYAWSYCUQWTBWQCWTBWQSZWSWOWPWSUPWTXTYBPZYFWSVEWOWPYBWSYGYDYB
      WSPXTYBYEYBWSVFVGVDBWQVHTVIWOWPWQCSZWSWOWPYHWOXKCVJWPYHVQXLCVKECVLVMVRUHV
      NFBCVOVPXRXHHOZVSZNZHVTXSXGFHKWAYKXSHYKXIYIXHYKXIYJQYIXHYJWBHWCWDYKYIXHJY
      IYJJHWEXHYJYIWFWGWHWJWITWHXGXDFXAKXEXANXFXCCXEXABLWKUJWLWMWN $.
    $( $j usage 'fineqvnttrclselem2' avoids 'ax-inf' 'ax-inf2'; $)
  $}

  ${
    $d F d $.  $d A x y $.  $d F x y $.  $d N a v $.  $d a x y $.
    $d B a d v $.
    fineqvnttrclselem3.1 $e |- R = { <. x , y >. | ( x e. A /\ x = suc y ) } $.
    fineqvnttrclselem3.2 $e |- A = _om $.
    fineqvnttrclselem3.3 $e |- F =
        ( v e. suc suc N |-> U. { d e. On | ( v +o d ) = B } ) $.
    $( Lemma for ~ fineqvnttrclse .  (Contributed by BTernaryTau,
       12-Jan-2026.) $)
    fineqvnttrclselem3 $p |- ( ( B e. ( _om \ 1o ) /\ N e. B ) ->
        A. a e. suc N ( F ` a ) R ( F ` suc a ) ) $=
      ( com wcel wa csuc wceq coa co c1o cdif cfv wbr w3a con0 crab cuni eqeq1d
      cv oveq1 rabbidv unieqd elelsuc adantl fineqvnttrclselem1 fvmptd3 eqeltrd
      adantr 3adant2 eleqtrrdi fineqvnttrclselem2 eldifi elnn ancoms sylan word
      syl3an3 wb peano2 nnord ordsucelsuc biimpa stoic3 syld3an3 eqtr4d 3adant3
      3syl 3adant1 3ad2ant1 syld3an2 nnacom suceqd nnasuc 3eqtr4d eqeq2d nnacan
      syl bitr3d syl3anc mpbid eleq1 eqeq1 anbi12d suceq anbi2d sylanbrc 3expia
      fvex brab ralrimiv ) ENUAUBOZHEOZPZIUJZGUCZXEQZGUCZFUDZIHQZXBXCXEXJOZXIXB
      XCXKUEZXFDOZXFXHQZRZXIXLXFNDXBXKXFNOZXCXBXKPZXFXEJUJZSTZERZJUFUGZUHZNXQCX
      ECUJZXRSTZERZJUFUGZUHZYBXJQZGNMYCXERZYFYAYIYEXTJUFYIYDXSEYCXEXRSUKUIULUMX
      KXEYHOZXBXEXJUNZUOXBYBNOXKXEEJUPUSZUQYLURUTZLVAXLXEXFSTZXGXHSTZRZXOXLYNEY
      OXKXBXCYJYNERYKCXEEGHJMVBVHXBXCXKXGYHOZYOERXBXCHNOZXKYQXBENOZXCYRENUAVCXC
      YSYRHEVDVEVFZYRXKYQYRXJNOZXJVGXKYQVIHVJZXJVKXEXJVLVRVMZVNCXGEGHJMVBVOVPXL
      XENOZXPXHNOZYPXOVIXBXCUUAXKUUDXDYRUUAYTUUBWHXKUUAUUDXEXJVDVEVNYMXBYRXCXKU
      UEXBXCYRXKYTVQXBYRXKUEZXHXGXRSTZERZJUFUGZUHZNUUFCXGYGUUJYHGNMYCXGRZYFUUIU
      UKYEUUHJUFUUKYDUUGEYCXGXRSUKUIULUMYRXKYQXBUUCVSXBYRUUJNOXKXGEJUPVTZUQUULU
      RWAUUDXPUUEUEZYNXEXNSTZRZYPXOUUMUUNYOYNUUDUUEUUNYORXPUUDUUEPZUUNXHXGSTZYO
      UUPXEXHSTZQXHXESTZQZUUNUUQUUPUURUUSXEXHWBWCXEXHWDUUEUUDUUQUUTRXHXEWDVEWEU
      UDXGNOUUEYOUUQRXEVJXGXHWBVFVPUTWFUUEUUDXPXNNOUUOXOVIXHVJXEXFXNWGVHWIWJWKA
      UJZDOZUVABUJZQZRZPXMXFUVDRZPXMXOPABXFXHFXEGWSXGGWSUVAXFRUVBXMUVEUVFUVAXFD
      WLUVAXFUVDWMWNUVCXHRZUVFXOXMUVGUVDXNXFUVCXHWOWFWPKWTWQWRXA $.
    $( $j usage 'fineqvnttrclselem3' avoids 'ax-inf' 'ax-inf2'; $)
  $}

  ${
    $d A t u $.  $d R w z $.  $d R t u $.  $d d s u $.  $d R a f n $.
    $d A w x y z $.  $d a d e n u v $.  $d a d f n u v $.  $d a d n u v x y $.
    fineqvnttrclse.1 $e |- R = { <. x , y >. | ( x e. A /\ x = suc y ) } $.
    fineqvnttrclse.2 $e |- A = _om $.
    $( A counterexample demonstrating that ~ ttrclse does not hold when all
       sets are finite.  (Contributed by BTernaryTau, 12-Jan-2026.) $)
    fineqvnttrclse $p |- ( Fin = _V -> ( R Se A /\ -. t++ ( R |` A ) Se A ) )
        $=
      ( vu vn vd vw cvv wceq cv wcel com c1o c0 wa coa con0 vt vf va vv vs cres
      ve vz cfn cttrcl wse wn crab wral cdif ominf 1onn nnfi ax-mp difinf mp2an
      wbr eleq2 mtbii wss difss sseqtrri csuc wfn cfv w3a wex wne eldifi eldifn
      wrex 0lt1o eleq1 mpbiri necon3bi nnsuc eqcom rexbii sylib syl2anc co cuni
      syl cmpt sucexg sucex mptex fineqvnttrclselem1 elexd ralrimivw eqid fnmpt
      elv a1i adantr word nnon eloni wb ordeq adantl mpbird 0elsuc simpl eqeq1d
      oveq1 rabbidv unieqd fvmptd3 csn rabbiia rabsn eqtrid unisnv eqtrdi eqtrd
      weq oa0r sucid ad2antlr oa0 oveq2 syl5ibrcom wreu 3ad2ant1 unieqi jca vex
      0elon fveq1 anbi12d sylibr cdm con3i df-se ssid mpan2 simp2 simp3 reu2eqd
      oawordeu anidms 3expia impbid bitr4d rabbidva 0ex unisn eqtri sylan mpbii
      adantlr cbvrabv mpteq2i fineqvnttrclselem3 sylan2 fneq1 breq12d 3anbi123d
      3jca ralbidv spcedv ex reximdv mpd brttrcl2 relopabi copab dmeqi dmopabss
      wrel eqsstri relssres ttrcleq breqi rgen ssrab mpbir2an ssexg mpan peano1
      eleqtrri breq2 eleq1d rspcv 3syl sylnibr eleq1w eqeq1 suceq eqeq2d anbi2d
      wi brab bilani biimpri impbii rabbia2 cab weu eueqi rabssab ssexi eqeltri
      euabex rgenw mpbir jctil ) UIKLZCDCUFZUJZUKZULCDUKZUXNGMZUAMZUXPVBZGCUMZK
      NZUACUNZUXQUXNOPUOZKNZULUXSQUXPVBZGCUMZKNZULUYDULUXNUYEUINZUYFOUINULPUINZ
      UYJULUPPONUYKUQPURUSOPUTVAUIKUYEVCVDUYIUYFUYEUYHVEZUYIUYFUYLUYECVEUYGGUYE
      UNUYEOCOPVFFVGUYGGUYEUXSUYENZUXSQDUJZVBZUYGUYMUBMZHMZVHZVHZVIZQUYPVJZUXSL
      ZUYRUYPVJZQLZRZUCMZUYPVJZVUFVHZUYPVJZDVBZUCUYRUNZVKZUBVLZHOVPZUYOUYMUYRUX
      SLZHOVPZVUNUYMUXSONZUXSQVMZVUPUXSOPVNZUYMUXSPNZULVURUXSOPVOVUTUXSQUXSQLVU
      TQPNVQUXSQPVRVSVTWHVUQVURRUXSUYRLZHOVPVUPHUXSWAVVAVUOHOUXSUYRWBWCWDWEUYMV
      UOVUMHOUYMVUOVUMUYMVUORZVULUDUYSUDMZIMZSWFZUXSLZITUMZWGZWIZUYSVIZQVVIVJZU
      XSLZUYRVVIVJZQLZRZVUFVVIVJZVUHVVIVJZDVBZUCUYRUNZVKUBKVVIVVIKNVVBUDUYSVVHU
      YRUYRKNHUYQKWJWRZWKWLWSVVBVVJVVOVVSUYMVVJVUOUYMVVHKNZUDUYSUNVVJUYMVWAUDUY
      SUYMVVHOVVCUXSIWMWNWOUDUYSVVHVVIKVVIWPZWQWHWTVVBVVLVVNVVBQUYSNZUYMVVLVVBU
      YRXAZVWCVVBVWDUXSXAZUYMVWEVUOUYMUXSTNZVWEUYMVUQVWFVUSUXSXBWHZUXSXCWHWTVUO
      VWDVWEXDUYMUYRUXSXEXFXGUYRXHWHUYMVUOXIVWCUYMRZVVKQVVDSWFZUXSLZITUMZWGZUXS
      VWHUDQVVHVWLUYSVVIOVWBVVCQLZVVGVWKVWMVVFVWJITVWMVVEVWIUXSVVCQVVDSXKXJXLXM
      VWCUYMXIUYMVWLONVWCQUXSIWMXFXNUYMVWLUXSLZVWCUYMVWFVWNVWGVWFVWLUXSXOZWGUXS
      VWFVWKVWOVWFVWKIGYBZITUMVWOVWJVWPITVVDTNZVWIVVDUXSVVDYCXJXPITUXSXQXRXMGXS
      XTWHXFYAWEVVBVVMUYRVVDSWFZUXSLZITUMZWGZQUYMVVMVXALVUOUYMUDUYRVVHVXAUYSVVI
      OVWBVVCUYRLZVVGVWTVXBVVFVWSITVXBVVEVWRUXSVVCUYRVVDSXKXJXLXMUYRUYSNUYMUYRV
      VTYDWSUYRUXSIWMXNWTUYMVWFVUOVXAQLVWGVWFVUORZVXAVVDQLZITUMZWGZQVXCVWTVXEVX
      CVWSVXDITVXCVWQRVWSUXSVVDSWFZUXSLZVXDVUOVWSVXHXDVWFVWQVUOVWRVXGUXSUYRUXSV
      VDSXKXJYEVWFVWQVXDVXHXDVUOVWFVWQRZVXDVXHVXIVXHVXDUXSQSWFZUXSLZVWFVXKVWQUX
      SYFZWTVXDVXGVXJUXSVVDQUXSSYGXJYHVWFVWQVXHVXDVWFVWQVXHVKZUXSUEMZSWFZUXSLZV
      XHVXKUETVVDQUEIYBVXOVXGUXSVXNVVDUXSSYGXJVXNQLVXOVXJUXSVXNQUXSSYGXJVWFVWQV
      XPUETYIZVXHVWFVXQVWFVWFRUXSUXSVEVXQUXSUUAUEUXSUXSUUFUUBUUGYJVWFVWQVXHUUCQ
      TNZVXMYNWSVWFVWQVXHUUDVWFVWQVXKVXHVXLYJUUEUUHUUIUUQUUJUUKXMVXFQXOZWGQVXEV
      XSVXRVXEVXSLYNITQXQUSYKQUULUUMUUNXTUUOYAYLVUOUYMUYQUXSNZVVSVUOUYQUYRNVXTU
      YQHYMYDUYRUXSUYQVCUUPABUDCUXSDVVIUYQUCUGEFUDUYSVVHVVCUGMZSWFZUXSLZUGTUMZW
      GVVGVYDVVFVYCIUGTIUGYBVVEVYBUXSVVDVYAVVCSYGXJUURYKUUSUUTUVAUVEUYPVVILZUYT
      VVJVUEVVOVUKVVSUYSUYPVVIUVBVYEVUBVVLVUDVVNVYEVUAVVKUXSQUYPVVIYOXJVYEVUCVV
      MQUYRUYPVVIYOXJYPVYEVUJVVRUCUYRVYEVUGVVPVUIVVQDVUFUYPVVIYOVUHUYPVVIYOUVCU
      VFUVDUVGUVHUVIUVJUXSQDUBHUCUVKYQUXSQUXPUYNUXODLZUXPUYNLDUVPDYRZCVEVYFAMZC
      NZVYHBMZVHZLZRZABDEUVLVYGVYMABUVMZYRCDVYNEUVNVYLABCUVOUVQDCUVRVAUXODUVSUS
      UVTYQUWAUYGGCUYEUWBUWCUYEUYHKUWDUWEYSUYDUYIQCNUYDUYIUWRQOCUWFFUWGUYCUYIUA
      QCUXTQLZUYBUYHKVYOUYAUYGGCUXTQUXSUXPUWHXLUWIUWJUSYSUWKUAGCUXPYTUWLUXRJMZU
      HMZDVBZJCUMZKNZUHCUNVYTUHCVYSVYPVYQVHZLZJCUMZKVYRWUBJCCVYPCNZVYRRWUDWUBRZ
      VYRWUEWUDVYMWUDVYPVYKLZRWUEABVYPVYQDJYMUHYMZAJYBVYIWUDVYLWUFAJCUWMVYHVYPV
      YKUWNYPBUHYBZWUFWUBWUDWUHVYKWUAVYPVYJVYQUWOUWPUWQEUWSZUWTWUEWUDVYRWUDWUBX
      IVYRWUEWUIUXAYLUXBUXCWUCWUBJUXDZWUBJUXEWUJKNJWUAVYQWUGWKUXFWUBJUXJUSWUBJC
      UXGUXHUXIUXKUHJCDYTUXLUXM $.
    $( $j usage 'fineqvnttrclse' avoids 'ax-inf' 'ax-inf2'; $)
  $}

  ${
    $d A w z $.  $d F w x y z $.
    fineqvinfep.1 $e |- A = { ( F ` (/) ) } $.
    $( A counterexample demonstrating that ~ tz9.1 does not hold when all sets
       are finite and an infinite descending ` e. ` -chain exists.
       (Contributed by BTernaryTau, 18-Feb-2026.) $)
    fineqvinfep $p |- ( ( Fin = _V /\ F : _om -1-1-> _V /\ A. x e. _om
        ( F ` suc x ) e. ( F ` x ) ) -> -. E. y ( A C_ y /\ Tr y ) ) $=
      ( vw cfn cvv wceq com cv cfv wcel wss wa wn wi c0 fveq2 eleq1d vz wf1 w3a
      csuc wral wtr vex eleq2 mpbiri 3ad2ant1 cima simp2 csn fvex snid eleqtrri
      sseldd 3simpb suceq fveq2d eleq12d rspcv trel expd com12 syl6 impd finds2
      a1i syl5 ralrimiv 3expib adantl wb wfun cdm f1fun f1dm eqimsscd funimass4
      syl2anc adantr sylibrd ominf crn wfn f1fn fnima f1ssr mpdan sylan2 ancoms
      syl f1fi mto imnani ssfi con3i imnan sylibr syld 3adant1 mt2d nexdv ) GHI
      ZJHDUBZAKZUDZDLZXGDLZMZAJUEZUCZCBKZNZXNUFZOZBXMXQXNGMZXEXFXRXLXEXRXNHMBUG
      GHXNUHUIUJXFXLXQXRPZQXEXFXLOZXQDJUKZXNNZXSXTXQFKZDLZXNMZFJUEZYBXLXQYFQXFX
      LXOXPYFXLXOXPUCZYEFJYCJMYGYEYERDLZXNMUAKZDLZXNMZYIUDZDLZXNMZYGFUAYCRIYDYH
      XNYCRDSTYCYIIYDYJXNYCYIDSTYCYLIYDYMXNYCYLDSTYGCXNYHXLXOXPULYHCMYGYHYHUMCY
      HRDUNUOEUPVIUQYGXLXPOYIJMZYKYNQZXLXOXPURYOXLXPYPYOXLYMYJMZXPYPQXKYQAYIJXG
      YIIZXIYMXJYJYRXHYLDXGYIUSUTXGYIDSVAVBXPYQYPXPYQYKYNXNYMYJVCVDVEVFVGVJVHVE
      VKVLVMXFYBYFVNZXLXFDVOJDVPZNYSJHDVQXFYTJJHDVRVSFJXNDVTWAWBWCXFYBXSQZXLXFY
      AGMZPZUUAXFUUBXFUUBOJGMZWDUUBXFUUDXFUUBJYADUBZUUDXFDWEZYANUUEXFYAUUFXFDJW
      FYAUUFIJHDWGJDWHWMVSJHYADWIWJJYADWNWKWLWOWPUUCYBXROZPUUAUUGUUBXRYBUUBXNYA
      WQWLWRYBXRWSWTWMWBXAXBXCXD $.
    $( $j usage 'fineqvinfep' avoids 'ax-inf' 'ax-inf2'; $)
  $}


$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Introduce ax-regs
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d ph y z $.  $d x y z $.
    $( A strong version of the Axiom of Regularity.  It states that if there
       exists a set with property ` ph ` , then there must exist a set with
       property ` ph ` such that none of its elements have property ` ph ` .
       This axiom can be derived from the axioms of ZF set theory as shown in
       ~ axregs , but this derivation relies on ~ ax-inf2 and is thus not
       possible in a finitist context.  (Contributed by BTernaryTau,
       29-Dec-2025.) $)
    ax-regs $a |- ( E. x ph -> E. y ( A. x ( x = y -> ph ) /\
        A. z ( z e. y -> -. A. x ( x = z -> ph ) ) ) ) $.
  $}

  ${
    $d w x y z $.
    $( Derivation of ~ ax-reg from ~ ax-regs and Tarski's FOL axiom schemes.
       This demonstrates the sense in which ~ ax-regs is a stronger version of
       ~ ax-reg .  (Contributed by BTernaryTau, 30-Dec-2025.) $)
    axreg $p |- ( E. y y e. x ->
        E. y ( y e. x /\ A. z ( z e. y -> -. z e. x ) ) ) $=
      ( vw wel wex weq wi wal wn wa ax-regs elequ1 equsalvw notbii imbi2i albii
      cbvexvw anbi12i exbii 3imtr3i ) DAEZDFDBGUBHDIZCBEZDCGUBHDIZJZHZCIZKZBFBA
      EZBFUJUDCAEZJZHZCIZKZBFUBDBCLUBUJDBDBAMZRUIUOBUCUJUHUNUBUJDBUPNUGUMCUFULU
      DUEUKUBUKDCDCAMNOPQSTUA $.
    $( $j usage 'axreg' avoids 'ax-9' 'ax-10' 'ax-11' 'ax-12' 'ax-13' 'ax-ext'
       'ax-rep' 'ax-sep' 'ax-nul' 'ax-pow' 'ax-pr' 'ax-un' 'ax-reg' 'ax-inf'
       'ax-inf2' 'ax-ac' 'ax-ac2' 'df-clab' 'df-cleq' 'df-clel'; $)
  $}

  ${
    $d A w x $.  $d A w y z $.
    $( A version of ~ ax-regs with a class variable instead of a wff variable.
       Axiom D in G&#246;del, _The Consistency of the Axiom of Choice and of
       the Generalized Continuum Hypothesis with the Axioms of Set Theory_
       (1940), p. 6.  (Contributed by BTernaryTau, 30-Dec-2025.) $)
    axregscl $p |- ( E. x x e. A ->
        E. y ( y e. A /\ A. z ( z e. y -> -. z e. A ) ) ) $=
      ( vw cv wcel wex wel wn wi wal eleq1w cbvexvw weq ax-regs equsalvw notbii
      wa imbi2i albii anbi12i exbii sylib sylbi ) AFDGZAHEFDGZEHZBFDGZCBIZCFDGZ
      JZKZCLZSZBHZUFUGAEAEDMNUHEBOUGKELZUJECOUGKELZJZKZCLZSZBHUPUGEBCPVBUOBUQUI
      VAUNUGUIEBEBDMQUTUMCUSULUJURUKUGUKECECDMQRTUAUBUCUDUE $.
    $( $j usage 'axregscl' avoids 'ax-9' 'ax-10' 'ax-11' 'ax-12' 'ax-13'
       'ax-ext' 'ax-rep' 'ax-sep' 'ax-nul' 'ax-pow' 'ax-pr' 'ax-un' 'ax-reg'
       'ax-inf' 'ax-inf2' 'ax-ac' 'ax-ac2' 'df-clab' 'df-cleq'; $)
  $}

  ${
    $d A x y $.
    $( Derivation of ~ zfregs using ~ ax-regs .  (Contributed by BTernaryTau,
       30-Dec-2025.) $)
    axregszf $p |- ( A =/= (/) -> E. x e. A ( x i^i A ) = (/) ) $=
      ( vy c0 wne cv wcel wex cin wceq wrex n0 wel wn wi wal wa axregscl rexbii
      disj1 df-rex bitr2i sylib sylbi ) BDEAFZBGZAHZUEBIDJZABKZABLUGUFCAMCFBGNO
      CPZQAHZUIAACBRUIUJABKUKUHUJABCUEBTSUJABUAUBUCUD $.
    $( $j usage 'axregszf' avoids 'ax-10' 'ax-11' 'ax-12' 'ax-13' 'ax-rep'
       'ax-sep' 'ax-nul' 'ax-pow' 'ax-pr' 'ax-un' 'ax-reg' 'ax-inf' 'ax-inf2'
       'ax-ac' 'ax-ac2' 'df-clab' 'df-cleq'; $)
  $}

  ${
    $d A x y $.
    $( Set (epsilon) induction.  This version of ~ setind replaces ~ zfregs
       with ~ axregszf .  (Contributed by BTernaryTau, 30-Dec-2025.) $)
    setindregs $p |- ( A. x ( x C_ A -> x e. A ) -> A = _V ) $=
      ( vy cv wss wcel wi wal cvv cdif c0 wceq cin wn ssindif0 weq sseq1 eleq1w
      wrex imbi12d spvv biimtrrid eldifn nsyli imp nrexdv axregszf necon1bi syl
      vdif0 sylibr ) ADZBEZULBFZGZAHZIBJZKLZBILUPCDZUQMKLZCUQSZNURUPUTCUQUPUSUQ
      FZUTNUPUTUSBFZVBUTUSBEZUPVCUSBOUOVDVCGACACPUMVDUNVCULUSBQACBRTUAUBUSIBUCU
      DUEUFVAUQKCUQUGUHUIBUJUK $.
    $( $j usage 'setindregs' avoids 'ax-reg' 'ax-inf' 'ax-inf2'; $)
  $}

  ${
    $d ph y $.  $d ps x $.  $d x y $.
    setinds2regs.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
    setinds2regs.2 $e |- ( A. y e. x ps -> ph ) $.
    $( Principle of set induction (or ` _E ` -induction).  If a property passes
       from all elements of ` x ` to ` x ` itself, then it holds for all
       ` x ` .  (Contributed by BTernaryTau, 31-Dec-2025.) $)
    setinds2regs $p |- ph $=
      ( cv cvv wcel vex cab cbvabv wss wi wceq setindregs ssabral sylbi eqabcri
      wral sylib mpg eqtri mpbir ) ACGZHICJACHACKBDKZHABCDELZUEUFMZUEUFIZNUFHOC
      CUFPUHAUIUHBDUETABDUEQFRACUFUGSUAUBUCSUD $.
    $( $j usage 'setinds2regs' avoids 'ax-reg' 'ax-inf' 'ax-inf2'; $)
  $}

  ${
    $d F x y $.
    $( There are no infinite descending ` e. ` -chains, proven using
       ~ ax-regs .  (Contributed by BTernaryTau, 18-Feb-2026.) $)
    noinfepfnregs $p |- ( F Fn _om -> E. x e. _om ( F ` suc x ) e/ ( F ` x ) )
        $=
      ( vy com wfn cv cima cin c0 wceq csuc cfv wnel wrex wne peano1 mpan2 wcel
      wb wa n0ii wss fnimaeq0 mtbiri neqned axregszf syl fvelimab adantr simprl
      ssid peano2 fnfvima mp3an2 sylan2 ad2ant2r ineq1 eqeq1d biimparc ad2ant2l
      wn minel syl2anc df-nel sylibr jca ex reximdv2 sylbid expimpd ancomsd imp
      rexlimddv ) BDEZCFZBDGZHZIJZAFZKZBLZVSBLZMZADNZCVPVNVPIOVRCVPNVNVPIVNVPIJ
      ZDIJZIDPUAVNDDUBZWEWFSDUKZDDBUCQUDUECVPUFUGVNVOVPRZVRTWDVNVRWIWDVNVRWIWDV
      NVRTZWIWBVOJZADNZWDVNWIWLSZVRVNWGWMWHADDVOBUHQUIWJWKWCADDWJVSDRZWKTZWNWCT
      WJWOTZWNWCWJWNWKUJWPWAWBRVAZWCWPWAVPRZWBVPHZIJZWQVNWNWRVRWKWNVNVTDRZWRVSU
      LVNWGXAWRWHDDBVTUMUNUOUPVRWKWTVNWNWKWTVRWKWSVQIWBVOVPUQURUSUTWAVPWBVBVCWA
      WBVDVEVFVGVHVIVJVKVLVM $.
    $( $j usage 'noinfepfnregs' avoids 'ax-reg' 'ax-inf' 'ax-inf2'; $)
  $}

  ${
    $d F x y $.
    $( There are no infinite descending ` e. ` -chains, proven using
       ~ ax-regs .  (Contributed by BTernaryTau, 18-Feb-2026.) $)
    noinfepregs $p |- E. x e. _om ( F ` suc x ) e/ ( F ` x ) $=
      ( vy com cres wfn cv csuc cfv wnel wrex noinfepfnregs peano2 fvresd fvres
      wcel neleq12d rexbiia wn syl sylib wbr wral fnres notbii rexnal sylbb2 c0
      weu wceq tz6.12-2 nel02 df-nel sylibr reximi pm2.61i ) BDEZDFZAGZHZBIZUSB
      IZJZADKZURUTUQIZUSUQIZJZADKVDAUQLVGVCADUSDPZVEVAVFVBVHUTDBUSMNUSDBOQRUAUR
      SZUSCGBUBCUIZSZADKZVDVIVJADUCZSVLURVMACDBUDUEVJADUFUGVKVCADVKVBUHUJZVCCUS
      BUKVNVAVBPSVCVBVAULVAVBUMUNTUOTUP $.
    $( $j usage 'noinfepregs' avoids 'ax-reg' 'ax-inf' 'ax-inf2'; $)
  $}

  ${
    $d A x y z $.  $d u w x y z $.
    tz9.1regs.1 $e |- A e. _V $.
    $( Every set has a transitive closure (the smallest transitive extension).
       This version of ~ tz9.1 depends on ~ ax-regs instead of ~ ax-reg and
       ~ ax-inf2 .  This suggests a possible answer to the third question posed
       in ~ tz9.1 , namely that the missing property is that countably infinite
       classes must obey regularity.  In ZF set theory we can prove this by
       showing that countably infinite classes are sets and thus ~ ax-reg
       applies to them directly, but in a finitist context it seems that an
       axiom like ~ ax-regs is required since countably infinite classes are
       proper classes.

       A related candidate for the missing property is the non-existence of
       infinite descending ` e. ` -chains, proven as ~ noinfep using ~ ax-reg
       and ~ ax-inf2 and as ~ noinfepregs using ~ ax-regs .  If all sets are
       finite, then the existence of such a chain implies there is a set which
       does not have a transitive closure, as shown in ~ fineqvinfep .
       (Contributed by BTernaryTau, 31-Dec-2025.) $)
    tz9.1regs $p |- E. x ( A C_ x /\ Tr x /\
        A. y ( ( A C_ y /\ Tr y ) -> x C_ y ) ) $=
      ( vz vw vu cv wss wtr wa wi wal w3a wex sseq1 albidv wral cvv wcel imbi1d
      wceq cleq1lem 3anbi13d exbidv weq cab cint cun 3simpa eximi intexab sylib
      ciun vex ralimi iunexg sylancr unexg ssun1 cuni uniun uniiun ssmin ss2iun
      rgenw ax-mp eqsstri ssun4 trint sseq2 anbi12d cbvabv eqabri simprbi triun
      treq mprg df-tr mpbi unssi mpbir ssel trss sylan9 simpr jctird crab rabab
      inteqi intminss mpan eqsstrrid ralrimiv iunss sylibr biimpi syldan ax-gen
      syl6 3pm3.2i imbi2d 3anbi123d spcegv cbvexvw imbitrdi mpisyl setinds2regs
      unss vtocl ) EHZAHZIZXLJZXKBHZIZXOJZKZXLXOIZLZBMZNZAOZCXLIZXNCXOIXQKZXSLZ
      BMZNZAOECDXKCUBZYBYHAYIXMYDYAYGXNXKCXLPYIXTYFBYIXRYEXSXQXKCXOUCUAQUDUEYCF
      HZXLIZXNYJXOIZXQKZXSLZBMZNZAOZEFEFUFZYBYPAYRXMYKYAYOXNXKYJXLPYRXTYNBYRXRY
      MXSXQXKYJXOUCUAQUDUEYQFXKRZXKFXKYKXNKZAUGZUHZUNZUIZSTZXKUUDIZUUDJZXRUUDXO
      IZLZBMZNZYCYSXKSTZUUCSTZUUEEUOZYSUULUUBSTZFXKRUUMUUNYQUUOFXKYQYTAOUUOYPYT
      AYKXNYOUJUKYTAULUMUPFXKUUBSSUQURXKUUCSSUSURUUFUUGUUJXKUUCUTUUGUUDVAZUUDIU
      UPXKVAZUUCVAZUIUUDXKUUCVBUUQUURUUDUUQUUCIUUQUUDIUUQFXKYJUNZUUCFXKVCYJUUBI
      ZFXKRUUSUUCIUUTFXKXNAYJVDVFFXKYJUUBVEVGVHUUQUUCXKVIVGUURUUCIZUURUUDIUUCJZ
      UVAUUBJZFXKRUVBUVCFXKXQUVCBUUABUUAVJXOUUATYLXQYMBUUAYTYMABABUFYKYLXNXQXLX
      OYJVKXLXOVQVLZVMVNVOVRVFFXKUUBVPVGUUCVSVTUURUUCXKVIVGWAVHUUDVSWBUUIBXPXQU
      UCXOIZUUHXRUUBXOIZFXKRUVEXRUVFFXKXRYJXKTZYMUVFXRUVGYLXQXPUVGYJXOTXQYLXKXO
      YJWCXOYJWDWEXPXQWFWGYMUUBYTASWHZUHZXOUVHUUAYTAWIWJXOSTYMUVIXOIBUOYTYMAXOS
      UVDWKWLWMWTWNFXKUUBXOWOWPXPUVEKUUHXKUUCXOXIWQWRWSXAUUEUUKXKGHZIZUVJJZXRUV
      JXOIZLZBMZNZGOYCUVPUUKGUUDSUVJUUDUBZUVKUUFUVLUUGUVOUUJUVJUUDXKVKUVJUUDVQU
      VQUVNUUIBUVQUVMUUHXRUVJUUDXOPXBQXCXDUVPYBGAGAUFZUVKXMUVLXNUVOYAUVJXLXKVKU
      VJXLVQUVRUVNXTBUVRUVMXSXRUVJXLXOPXBQXCXEXFXGXHXJ $.
    $( $j usage 'tz9.1regs' avoids 'ax-reg' 'ax-inf' 'ax-inf2'; $)
  $}

  $( The cumulative hierarchy of sets covers the universe.  This version of
     ~ unir1 replaces ~ setind with ~ setindregs .  (Contributed by
     BTernaryTau, 30-Dec-2025.) $)
  unir1regs $p |- U. ( R1 " On ) = _V $=
    ( vx cr1 con0 cima cuni wss wcel cvv wceq setindregs vex r1elss biimpri mpg
    cv wi ) AOZBCDEZFZQRGZPRHIAARJTSQAKLMN $.
  $( $j usage 'unir1regs' avoids 'ax-reg' 'ax-inf' 'ax-inf2'; $)

  ${
    $d A x y $.
    $( If every element in a transitive class is finite, then every element is
       also hereditarily finite.  This version of ~ trssfihf replaces
       ~ setinds2 with ~ setinds2regs .  (Contributed by BTernaryTau,
       20-Jan-2026.)  Use ` HF ` .  (Revised by BTernaryTau, 24-Oct-2026.) $)
    trssfihfregs $p |- ( ( Tr A /\ A C_ Fin ) -> A C_ HF ) $=
      ( vx vy wtr cfn wss wa chf cv wcel w3a wi weq eleq1w 3anbi1d imbi12d wral
      ssel2 ancoms a1d 3adant2 trel expcomd impcom 3adant3 simp2 simp3 ralrimiv
      a1i 3jcad ralim syl5 jcad elhf4 imbitrrdi setinds2regs 3expib com12 ssrdv
      ) ADZAEFZGZBAHBIZAJZVBVCHJZVDUTVAVEVDUTVAKZVELCIZAJZUTVAKZVGHJZLZBCBCMZVF
      VIVEVJVLVDVHUTVABCANOBCHNPVKCVCQZVFVCEJZVJCVCQZGVEVMVFVNVOVFVNLVMVDVAVNUT
      VAVDVNAEVCRSUAUIVFVICVCQVMVOVFVICVCVFVGVCJZVHUTVAVDUTVPVHLZVAUTVDVQUTVPVD
      VHAVGVCUBUCUDUEVFUTVPVDUTVAUFTVFVAVPVDUTVAUGTUJUHVIVJCVCUKULUMCVCUNUOUPUQ
      URUS $.
    $( $j usage 'trssfihfregs' avoids 'ax-reg' 'ax-inf' 'ax-inf2'; $)
  $}

  ${
    $d H w x y z $.
    $( The class of all hereditarily finite sets is the only class with the
       property that all sets are members of it iff they are finite and all of
       their elements are members of it.  This version of ~ eqhf replaces
       ~ setinds2 with ~ setinds2regs and ~ trssfihf with ~ trssfihfregs .
       (Contributed by BTernaryTau, 21-Jan-2026.)  Use ` HF ` .  (Revised by
       BTernaryTau, 24-Oct-2026.) $)
    eqhfregs $p |- ( H = HF <->
        A. x ( x e. H <-> ( x e. Fin /\ A. y e. x y e. H ) ) ) $=
      ( vz vw chf cv wcel cfn wral wa wb wal elhf4 eleq2w2 wss alimi weq eleq1w
      wi wceq ralbidv anbi2d bibi12d mpbiri biimp wtr simpr imim2i ralrid dftr5
      alrimiv sylibr simpl df-ss trssfihfregs syl2anc syl biimpr imbi12d imbi2d
      ralim anim2d biimtrid adantl cbvraldva2 anbi12d syl9r sylcom setinds2regs
      ra4v spvv ssrdv eqssd impbii ) CFUAZAGZCHZVQIHZBGZCHZBVQJZKZLZAMZVPWDAVPW
      DVQFHZVSVTFHZBVQJZKZLBVQNVPVRWFWCWIACFOVPWBWHVSVPWAWGBVQBCFOUBUCUDUEULWEC
      FWEVRWCTZAMZCFPZWDWJAVRWCUFQWKCUGZCIPZWLWKWBACJWMWKWBACWJVRWBTAWCWBVRVSWB
      UHUIQUJABCUKUMWKVRVSTZAMWNWJWOAWCVSVRVSWBUNUIQACIUOUMCUPUQURWEWCVRTZAMZFC
      PWDWPAVRWCUSQWQDFCWQDGZFHZWRCHZTZTWQEGZFHZXBCHZTZTZDEDERZXAXEWQXGWSXCWTXD
      DEFSDECSUTVAXFEWRJWQXEEWRJZXAWQXEEWRVKXHWSWRIHZXDEWRJZKZWQWTWSXIXCEWRJZKX
      HXKEWRNXHXLXJXIXCXDEWRVBVCVDWPXKWTTADADRZWCXKVRWTXMVSXIWBXJADISXMWAXDBEVQ
      WRBERZWAXDLXMBECSVEXMXNUNVFVGADCSUTVLVHVIVJVMURVNVO $.
    $( $j usage 'eqhfregs' avoids 'ax-reg' 'ax-inf' 'ax-inf2'; $)
  $}

  $( All sets are finite iff all sets are hereditarily finite.  (Contributed by
     BTernaryTau, 30-Dec-2025.)  Use ` HF ` .  (Revised by BTernaryTau,
     24-Oct-2026.) $)
  fineqvhfbregs $p |- ( Fin = _V <-> HF = _V ) $=
    ( vx cfn cvv wceq chf cr1 con0 cima cuni com df-hf fineqvomon unieqd eqtrid
    imaeq2d unir1regs eqtrdi wss cv hffi ssriv sseq1 mpbii vss sylib impbii ) B
    CDZECDZUGEFGHZIZCUGEFJHZIUJKUGUKUIUGJGFLOMNPQUHCBRZUGUHEBRULAEBASTUAECBUBUC
    BUDUEUF $.
  $( $j usage 'fineqvhfbregs' avoids 'ax-reg' 'ax-inf' 'ax-inf2'; $)


$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Derive ax-regs
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d ph y z $.  $d x y z $.
    $( Derivation of ~ ax-regs from the axioms of ZF set theory.  (Contributed
       by BTernaryTau, 29-Dec-2025.) $)
    axregs $p |- ( E. x ph -> E. y ( A. x ( x = y -> ph ) /\
        A. z ( z e. y -> -. A. x ( x = z -> ph ) ) ) ) $=
      ( cab c0 wne cv wcel wel wa wex wn weq wi wal wsb df-clab sb6 bitri exnal
      wral zfregs2 df-ral notbii annim anbi2ci df-an con2bii albii alnex bitr2i
      abn0 anbi12i bitr3i exbii 3bitr2i 3imtr3i ) ABEZFGDHUSIZDCJZKZDLZCUSUBZMZ
      ABLBCNAOBPZVABDNAOBPZMOZDPZKZCLZCDUSUCABUMVECHUSIZVCOZCPZMVMMZCLVKVDVNVCC
      USUDUEVMCUAVOVJCVOVLVCMZKVJVLVCUFVLVFVPVIVLABCQVFACBRABCSTVIVBMZDPVPVHVQD
      VBVHVBVAVGKVHMUTVGVAUTABDQVGADBRABDSTUGVAVGUHTUIUJVBDUKULUNUOUPUQUR $.
    $( $j usage 'axregs' avoids 'ax-regs'; $)
  $}


$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  ZFC axioms with reduced distinct variable conditions
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d w x y $.  $d ph w y z $.
    $( A generalization of ~ ax-sep in which ` x ` and ` z ` need not be
       distinct.  This theorem scheme bundles ~ ax-sep with the degenerate
       instance ` E. y A. z ( z e. y <-> ( z e. z /\ ph ) ) ` which is
       satisfied by the existence of the empty set.  Usage of this theorem is
       discouraged because it depends on ~ ax-13 .  (Contributed by
       BTernaryTau, 21-May-2026.)  (New usage is discouraged.) $)
    axsepg2 $p |- E. y A. x ( x e. y <-> ( x e. z /\ ph ) ) $=
      ( vw wel wa wb wal wex weq wn cv nfcvd nfeld nfvd wi anbi1d biimpd al2imi
      nfv nfnae nfcvf nfand nfbid nfald nfexd dveeq2 naecoms elequ2 bibi2d syl6
      eximdv elequ1 bibi12d syld ax-sep ax-gen ax-nul elirrv intnanr nbn biimpi
      axc11 alimi eximii dvelimalcasei spi ) BCFZBDFZAGZHZBIZCJZDVIBEFZAGZHZBIZ
      CJZDCFZDDFZAGZHZDIZCJZVNDBEDBKZDIZLZVRDCWHCUAWHVQDBDBBUBWHVIVPDWHDBMZCMZD
      BUCZWHDWJNOWHVOADWHDWIEMZWKWHDWLNOWHADPUDUEUFUGWHVNEPWHEDKZWMBIZVSVNQWMWN
      QBDBDEUHUIWNVRVMCWMVQVLBWMVQVLWMVPVKVIWMVOVJAEDBUJRUKSTUMULWGWDVMCWGWDVLD
      IVMWFWCVLDWFWCVLWFVTVIWBVKDBCUNWFWAVJADBDUNRUOSTVLDBVDUPUMVSEABCEUQURWEDV
      TLZDIWDCCDUSWOWCDWOWCWBVTWAADUTVAVBVCVEVFURVGVH $.
  $}

  ${
    $d x z $.  $d ph w y $.  $d ph w z $.  $d w x y $.
    $( A generalization of ~ ax-sep in which ` y ` and ` z ` need not be
       distinct.  This theorem scheme bundles ~ ax-sep with the degenerate
       instance ` E. y A. x ( x e. y <-> ( x e. y /\ ph ) ) ` which is
       satisfied by the existence of the empty set.  Usage of this theorem is
       discouraged because it depends on ~ ax-13 .  (Contributed by
       BTernaryTau, 3-Aug-2025.)  (New usage is discouraged.) $)
    axsepg3 $p |- E. y A. x ( x e. y <-> ( x e. z /\ ph ) ) $=
      ( vw wel wa wb wal weq wn nfv nfvd cv nfcvf nfcrd wi elequ2 biimpd alimdv
      nfand nfbid nfald bibi1d a1i anbi1d bibi2d sps ax-sep ax-nul bianfd alimi
      id eximii dvelimexcasei ) BEFZBDFZAGZHZBIZBCFZVAAGZHZBIZVAURHZBIZCDECDJZC
      IKZUSCBVHBLVHUPURCVHUPCMVHUQACVHCBDNCDOPVHACMUAUBUCVHVFEMECJZUTVFQQVHVIUS
      VEBVIUSVEVIUPVAURECBRUDSTUEVGVDVFQCVGVCVEBVGVCVEVGVBURVAVGVAUQACDBRUFUGST
      UHABEDUIVAKZBIVDCCBUJVJVCBVJVAAVJUMUKULUNUO $.
  $}

  ${
    $d ph w y $.  $d ph w z $.  $d w x z $.  $d v x y $.
    $( Alternate proof of ~ axsepg3 , derived directly from ~ ax-sep with no
       additional set theory axioms.  (Contributed by BTernaryTau, 3-Aug-2025.)
       (Proof modification is discouraged.)  (New usage is discouraged.) $)
    axsepg3ALT $p |- E. y A. x ( x e. y <-> ( x e. z /\ ph ) ) $=
      ( vw vv wel wa wb wal weq wn nfv nfvd wi elequ2 biimpd alimdv ax-sep wfal
      cv nfcvf nfcrd nfand nfbid nfald bibi1d a1i anbi1d bibi2d sps intnan mtoi
      fal biimp bianfd alimi eximii dvelimexcasei ) BEGZBDGZAHZIZBJZBCGZVEAHZIZ
      BJZVEVBIZBJZCDECDKZCJLZVCCBVLBMVLUTVBCVLUTCNVLVAACVLCBDUACDUBUCVLACNUDUEU
      FVLVJENECKZVDVJOOVLVMVCVIBVMVCVIVMUTVEVBECBPUGQRUHVKVHVJOCVKVGVIBVKVGVIVK
      VFVBVEVKVEVAACDBPUIUJQRUKABEDSVEBFGZTHZIZBJVHCTBCFSVPVGBVPVEAVPVEVOTVNUNU
      LVEVOUOUMUPUQURUS $.
    $( $j usage 'axsepg3ALT' avoids 'ax-nul'; $)
  $}

  ${
    $d ph w y $.  $d w x y $.  $d w y z $.
    $( A generalization of ~ ax-sep that combines ~ axsepg and ~ axsepg2 into a
       single theorem scheme.  Unlike ~ ax-sep , this scheme lacks a distinct
       variable condition for ` ph ` and ` z ` as well as for ` x ` and ` z ` .
       Usage of this theorem is discouraged because it depends on ~ ax-13 .
       (Contributed by BTernaryTau, 24-May-2026.)
       (New usage is discouraged.) $)
    axsepg4 $p |- E. y A. x ( x e. y <-> ( x e. z /\ ph ) ) $=
      ( vw wel wa wb wal wex wnf weq wn nfa1 anbi1d biimpd al2imi eximdv elequ1
      wi a1i nfvd sp dveeq2 naecoms elequ2 bibi2d syl6 syl7 bibi12d syld axsepg
      axc11 gen2 ax-nul elirrv intnanr biimpi alimi eximii ax-gen dvelimalcasei
      nbn spi ) BCFZBDFZAGZHZBIZCJZDVEBEFZAGZHZBIZCJZDIZDCFZDDFZAGZHZDIZCJZVJDB
      EVPDKDBLZDIZMZVODNUAWEVJEUBVPVOWEEDLZVJVODUCWEWFWFBIZVOVJTWFWGTBDBDEUDUEW
      GVNVICWFVMVHBWFVMVHWFVLVGVEWFVKVFAEDBUFOUGPQRUHUIWDWAVICWDWAVHDIVIWCVTVHD
      WCVTVHWCVQVEVSVGDBCSWCVRVFADBDSOUJPQVHDBUMUKRVOEDABCEULUNWBDVQMZDIWACCDUO
      WHVTDWHVTVSVQVRADUPUQVCURUSUTVAVBVD $.
  $}

  ${
    $d w z $.  $d ph w y $.  $d w x y $.
    $( A generalization of ~ ax-sep that combines ~ axsepg , ~ axsepg2 , and
       ~ axsepg3 into a single theorem scheme.  Unlike ~ ax-sep , this scheme
       lacks a distinct variable condition for ` ph ` and ` z ` , for ` x ` and
       ` z ` , and for ` y ` and ` z ` .  Usage of this theorem is discouraged
       because it depends on ~ ax-13 .  (Contributed by BTernaryTau,
       24-May-2026.)  (New usage is discouraged.) $)
    axsepg5 $p |- E. y A. x ( x e. y <-> ( x e. z /\ ph ) ) $=
      ( vw wel wa wb wal weq wn nfnae nfvd cv nfcvf nfcrd nfand elequ2 biimpd
      wi nfbid nfald bibi1d albidv a1i nfae anbi1d bibi2d alimd axsepg4 axsepg3
      sps dvelimexcasei ) BEFZBDFZAGZHZBIZBCFZUSAGZHZBIUSUPHZBIZCDECDJZCIZKZUQC
      BCDBLVFUNUPCVFUNCMVFUOACVFCBDNCDOPVFACMQUAUBVFVCEMECJZURVCTTVFVGURVCVGUQV
      BBVGUNUSUPECBRUCUDSUEVEVAVBBCDBUFVDVAVBTCVDVAVBVDUTUPUSVDUSUOACDBRUGUHSUL
      UIABEDUJABCCUKUM $.
  $}

  ${
    $d x z $.  $d y z $.
    $( A generalization of ~ ax-nul in which ` x ` and ` y ` need not be
       distinct.  This theorem scheme bundles ~ ax-nul with the degenerate
       instance ` E. x A. x -. x e. x ` which is satisfied by ~ elirrv .  Usage
       of this theorem is discouraged because it depends on ~ ax-13 .
       (Contributed by BTernaryTau, 3-Aug-2025.)
       (New usage is discouraged.) $)
    axnulg $p |- E. x A. y -. y e. x $=
      ( vz wel wn wal weq nfnae cv nfcvf nfcvd nfeld nfnd nfald nfvd wi naecoms
      dveeq2 notbid biimpd elequ2 al2imi syl6 wb elequ1 sps dral1 ax-nul elirrv
      ax-gen exgen dvelimexcasei ) BCDZEZBFZAADZEZAFZBADZEZBFZABCABGZAFZEZUNABA
      BBHVDUMAVDABICIZABJVDAVEKLMNVDVACOVDCAGZVFBFZUOVAPVFVGPBABACRQVFUNUTBVFUN
      UTVFUMUSCABUASTUBUCVCURVAUQUTABVBUQUTUDAVBUPUSABAUESUFUGTCBUHURAUQAAUIUJU
      KUL $.
  $}

  ${
    $d v x y z $.  $d v w x z $.
    $( A generalization of ~ ax-pow that combines it and ~ zfpow into a single
       theorem scheme.  Unlike ~ ax-pow , this scheme lacks a distinct variable
       condition for ` y ` and ` w ` .  (Contributed by BTernaryTau,
       26-May-2026.) $)
    axpowg $p |- E. y A. z ( A. w ( w e. z -> w e. x ) -> z e. y ) $=
      ( vv wel wi wal wex ax-pow elequ1 imbi12d cbvalvw imbi1i albii exbii mpbi
      weq ) ECFZEAFZGZEHZCBFZGZCHZBIDCFZDAFZGZDHZUCGZCHZBIABCEJUEUKBUDUJCUBUIUC
      UAUHEDEDRSUFTUGEDCKEDAKLMNOPQ $.
  $}

  ${
    $d v x y z $.  $d v w y z $.
    $( A generalization of ~ ax-pow in which ` x ` and ` w ` need not be
       distinct.  This theorem scheme bundles ~ ax-pow with the degenerate
       instance ` E. y A. z ( A. x ( x e. z -> x e. x ) -> z e. y ) ` which is
       satisfied by the existence of a set that contains all empty sets (see
       ~ axprlem1 ).  Usage of this theorem is discouraged because it depends
       on ~ ax-13 .  (Contributed by BTernaryTau, 26-May-2026.)
       (New usage is discouraged.) $)
    axpowg2 $p |- E. y A. z ( A. w ( w e. z -> w e. x ) -> z e. y ) $=
      ( vv wel wi wal wex weq wn cv nfcvd nfeld nfimd nfald nfvd equcoms al2imi
      nfv nfnae nfcvf nfexd dveeq2 naecoms imim2d imim1d alimdv eximdv syl6 ax8
      ax9v2 axc11r imim12d syld ax-pow ax-gen axprlem1 elirrv mtt ax-mp biimpri
      wb alimi imim1i eximii dvelimalcasei spi ) DCFZDAFZGZDHZCBFZGZCHZBIZAVIDE
      FZGZDHZVMGZCHZBIZACFZAAFZGZAHZVMGZCHZBIZVPADEADJZAHZKZWAABWLBTWLVTACWLCTW
      LVSVMAWLVRADADDUAWLVIVQAWLADLZCLZADUBZWLAWNMNWLAWMELZWOWLAWPMNOPWLVMAQOPU
      CWLVPEQWLEAJZWQDHZWBVPGWQWRGDADAEUDUEWRWAVOBWRVTVNCWRVLVSVMWQVKVRDWQVJVQV
      IVJVQGAEAEDULRUFSUGUHUIUJWKWHVOBWKWGVNCWKVLWFVMWKVLVKAHWFVKDAUMWJVKWEAWJW
      CVIVJWDADCUKVJWDGDADAAUKRUNSUOUGUHUIWBEEBCDUPUQWIAWCKZAHZVMGZCHWHBBCAURXA
      WGCWFWTVMWEWSAWSWEWDKWSWEVCAUSWDWCUTVAVBVDVEVDVFUQVGVH $.
  $}

  ${
    $d v w z $.  $d v x y z $.
    $( A generalization of ~ ax-pow that combines ~ axpowg and ~ axpowg2 into a
       single theorem scheme.  Unlike ~ ax-pow , this scheme lacks a distinct
       variable condition for ` y ` and ` w ` as well as for ` x ` and ` w ` .
       Usage of this theorem is discouraged because it depends on ~ ax-13 .
       (Contributed by BTernaryTau, 26-May-2026.)
       (New usage is discouraged.) $)
    axpowg3 $p |- E. y A. z ( A. w ( w e. z -> w e. x ) -> z e. y ) $=
      ( vv wel wi wal wex weq wn nfnae nfv nfcvd nfeld nfimd nfald nfvd equcoms
      cv nfcvf nfexd dveeq2 naecoms nfal ax9v2 imim2d al2imi imim1d alimdv syl6
      eximd nfae axc11r ax8 imim12d syld axpowg ax-gen axprlem1 wb elirrv ax-mp
      mtt biimpri alimi imim1i eximii dvelimalcasei spi ) DCFZDAFZGZDHZCBFZGZCH
      ZBIZAVKDEFZGZDHZVOGZCHZBIZACFZAAFZGZAHZVOGZCHZBIZVRADEADJZAHZKZWCABADBLWN
      WBACWNCMWNWAVOAWNVTADADDLWNVKVSAWNADTZCTZADUAZWNAWPNOWNAWOETZWQWNAWRNOPQW
      NVOARPQUBWNVRERWNEAJZWSDHZWDVRGWSWTGDADAEUCUDWTWCVQBWSBDWSBMUEWTWBVPCWTVN
      WAVOWSVMVTDWSVLVSVKVLVSGAEAEDUFSUGUHUIUJULUKWMWJVQBADBUMWMWIVPCWMVNWHVOWM
      VNVMAHWHVMDAUNWLVMWGAWLWEVKVLWFADCUOVLWFGDADAAUOSUPUHUQUIUJULWDEEBCDURUSW
      KAWEKZAHZVOGZCHWJBBCAUTXCWICWHXBVOWGXAAXAWGWFKXAWGVAAVBWFWEVDVCVEVFVGVFVH
      USVIVJ $.
  $}


$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Cardinality without the Axiom of Choice
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  $c kard $.

  $( Extend class definition to include the alternative cardinal size
     function. $)
  ckard $a class kard $.

  ${
    $d x y $.
    $( Define the alternative cardinal number function.  Under this definition,
       the cardinal number of a set is the set of all sets equinumerous to it
       and having the least possible rank.  Definition of [Enderton] p. 222.
       See ~ kardval for its value.  The principal theorem relating this type
       of cardinality to equinumerosity is ~ kardeng .  Our notation is from
       Enderton and differentiates this function from the standard cardinal
       size function defined in ~ df-card .  (Contributed by BTernaryTau,
       2-Jul-2026.) $)
    df-kard $a |- kard = ( x e. _V |-> Scott { y | y ~~ x } ) $.
  $}

  ${
    $d x y $.
    $( The ` kard ` class is a function on the universe.  This theorem depends
       on the Axiom of Regularity and the Axiom of Infinity, but it does not
       depend on the Axiom of Choice.  (Contributed by BTernaryTau,
       3-Jul-2026.) $)
    kardfn $p |- kard Fn _V $=
      ( vx vy cvv cv cen wbr cab cscott ckard scottex df-kard fnmpti ) ACBDADEF
      BGZHIMJABKL $.
    $( $j usage 'kardfn' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d A x y $.
    $( The value of the ` kard ` function.  This theorem depends on the Axiom
       of Regularity and the Axiom of Infinity, but it does not depend on the
       Axiom of Choice.  See also ~ kardval2 .  (Contributed by BTernaryTau,
       3-Jul-2026.) $)
    kardval $p |- ( kard ` A ) = Scott { x | x ~~ A } $=
      ( vy cvv wcel ckard cfv cv cen wbr cab cscott wceq breq2 scotteqd df-kard
      abbidv scottex wn c0 fvmpt fvprc scott0 eqtr4di wal simpr con3i encv nsyl
      wa alrimiv ab0 sylibr eqtr4d pm2.61i ) BDEZBFGZAHZBIJZAKZLZMCBURCHZIJZAKZ
      LVADFVBBMZVDUTVEVCUSAVBBURINQOCAPUTRUAUPSZUQTLZVAVFUQTVGBFUBUCUDVFUTTVFUS
      SZAUEUTTMVFVHAVFURDEZUPUJZUSVJUPVIUPUFUGURBUHUIUKUSAULUMOUNUO $.
    $( $j usage 'kardval' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d A x y $.
    $( The value of the ` kard ` function.  This theorem depends on the Axiom
       of Regularity and the Axiom of Infinity, but it does not depend on the
       Axiom of Choice.  See also ~ kardval .  (Contributed by BTernaryTau,
       3-Jul-2026.) $)
    kardval2 $p |- ( kard ` A ) =
        { x | ( x ~~ A /\ A. y ( y ~~ A -> ( rank ` x ) C_ ( rank ` y ) ) ) }
        $=
      ( ckard cfv cv cen wbr cab cscott crnk wss wi kardval breq1 scottab eqtri
      wal wa ) CDEAFZCGHZAIJUABFZCGHZTKEUBKELMBRSAIACNUAUCABTUBCGOPQ $.
    $( $j usage 'kardval2' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d x y $.
    $( The ` kard ` cardinality of the empty set is the singleton of the empty
       set.  (Contributed by BTernaryTau, 3-Jul-2026.) $)
    kard0 $p |- ( kard ` (/) ) = { (/) } $=
      ( vx vy c0 cvv wcel ckard cfv csn wceq 0ex cv cen wbr cscott breq2 abbidv
      cab scotteqd wtru wb en0 velsn bitr4i a1i eqabcdv scotteqi scottsn eqtrdi
      mptru eqtri df-kard snex fvmpt ax-mp ) CDECFGCHZIJACBKZAKZLMZBQZNZUODFUQC
      IZUTUPCLMZBQZNZUOVAUSVCVAURVBBUQCUPLOPRVDUONUOVCUOVCUOISVBBUOVBUPUOEZTSVB
      UPCIVEUPUABCUBUCUDUEUIUFCUGUJUHABUKCULUMUN $.
    $( $j usage 'kard0' avoids 'ax-rep' 'ax-pow' 'ax-un' 'ax-reg' 'ax-inf'
       'ax-inf2' 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d A x y $.  $d B x y $.
    $( Any member of the ` kard ` cardinal number of a set is equinumerous to
       the set.  Contrast with ~ cardne for ` card ` cardinals.  (Contributed
       by BTernaryTau, 3-Jul-2026.) $)
    elkarden $p |- ( A e. ( kard ` B ) -> A ~~ B ) $=
      ( vy vx ckard cfv wcel cen wbr cv crnk wss wi wal wceq breq1 fveq2 sseq1d
      wa imbi2d albidv anbi12d kardval2 elab2g ibi simpld ) ABEFZGZABHIZCJZBHIZ
      AKFZUJKFZLZMZCNZUHUIUPSZDJZBHIZUKURKFZUMLZMZCNZSUQDAUGUGURAOZUSUIVCUPURAB
      HPVDVBUOCVDVAUNUKVDUTULUMURAKQRTUAUBDCBUCUDUEUF $.
  $}

  ${
    $d A x $.
    $( Applying ` kard ` to a class yields the empty set iff the class is a
       proper class.  (Contributed by BTernaryTau, 3-Jul-2026.) $)
    kardeq0 $p |- ( ( kard ` A ) = (/) <-> -. A e. _V ) $=
      ( vx ckard cfv c0 wceq cvv wcel wn cv cen wbr cab cscott wne wex elissetv
      wi eqeng sylibr elv eximi syl abn0 scott0b necon3bii sylib kardval neeq1i
      necon2bi fvprc impbii ) ACDZEFAGHZIUNUMEUNBJZAKLZBMZNZEOZUMEOUNUQEOZUSUNU
      PBPZUTUNUOAFZBPVABAGQVBUPBVBUPRBUOAGSUAUBUCUPBUDTUQEUREUQUEUFUGUMUREBAUHU
      ITUJACUKUL $.
  $}

  ${
    $d A x $.  $d B x y $.
    $( Two sets are equinumerous iff their ` kard ` cardinal numbers are equal.
       Unlike ~ carden , this theorem does not depend on the Axiom of Choice,
       but it does depend on the Axiom of Regularity and the Axiom of Infinity.
       (Contributed by BTernaryTau, 3-Jul-2026.) $)
    kardeng $p |- ( A e. V -> ( ( kard ` A ) = ( kard ` B ) <-> A ~~ B ) ) $=
      ( vx vy ckard cfv wceq cen wbr fveqeq2 breq1 vex kardval karden vtoclbg
      cv ) DQZFGZBFGZHRBIJAFGTHABIJDACRATFKRABILERBSTDMERNEBNOP $.
    $( $j usage 'kardeng' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  $( If two sets are equinumerous, then their ` kard ` cardinal numbers are
     equal.  (Contributed by BTernaryTau, 4-Jul-2026.) $)
  kardenir $p |- ( A ~~ B -> ( kard ` A ) = ( kard ` B ) ) $=
    ( cen wbr ckard cfv wceq cvv wcel wb relen brrelex1i kardeng syl ibir ) ABC
    DZAEFBEFGZPAHIQPJABCKLABHMNO $.

  $( The empty set is the only set with cardinality zero.  This is the ` kard `
     version of ~ cardeq0 .  (Contributed by BTernaryTau, 3-Jul-2026.) $)
  kard0b $p |- ( ( kard ` A ) = ( kard ` (/) ) <-> A = (/) ) $=
    ( cvv wcel ckard cfv c0 wceq wb cen wbr kardeng en0 bitrdi wn fvprc wne csn
    0nep0 kard0 neeqtrri a1i eqnetrd neneqd eleq1 mpbiri con3i 2falsed pm2.61i
    0ex ) ABCZADEZFDEZGZAFGZHUJUMAFIJUNAFBKALMUJNZUMUNUOUKULUOUKFULADOFULPUOFFQ
    ULRSTUAUBUCUNUJUNUJFBCUIAFBUDUEUFUGUH $.

  $( A singleton has cardinality one.  (Contributed by BTernaryTau,
     4-Jul-2026.) $)
  kardsn $p |- ( A e. V -> ( kard ` { A } ) = ( kard ` 1o ) ) $=
    ( wcel csn c1o cen wbr ckard cfv wceq ensn1g cvv snex kardeng ax-mp sylibr
    wb ) ABCADZEFGZRHIEHIJZABKRLCTSQAMRELNOP $.

  ${
    $d A x y $.  $d B x y $.
    $( One set dominates another iff an element in its ` kard ` cardinality
       dominates an element in the second set's ` kard ` cardinality.
       (Contributed by BTernaryTau, 4-Jul-2026.) $)
    karddom $p |- ( A ~<_ B <->
        E. x e. ( kard ` A ) E. y e. ( kard ` B ) x ~<_ y ) $=
      ( cdom wbr cv ckard cfv wrex wcel wa wex wne cvv reldom kardeq0 sylib cen
      c0 brrelex1i necon2abii n0 brrelex2i 19.42v wi simpr a1i elkarden endomtr
      ancoms ensym domentr sylan2 stoic3 3expib syl2ani eximdv biimtrrid mpan2d
      jcad df-rex imbitrrdi ancld sylibr sylan com12 syl2an rexlimivv impbii
      mpd ) CDEFZAGZBGZEFZBDHIZJZACHIZJZVLVMVRKZVQLZAMZVSVLVTAMZWBVLVRTNZWCVLCO
      KZWDCDEPUAWEVRTCQUBRAVRUCRVLVTWAAVLVTVQVLVTVNVPKZVOLZBMZVQVLVTWFBMZWHVLVP
      TNZWIVLDOKZWJCDEPUDWKVPTDQUBRBVPUCRVTWILVTWFLZBMVLWHVTWFBUEVLWLWGBVLWLWFV
      OWLWFUFVLVTWFUGUHVTVLVMCSFZVNDSFZVOWFVMCUIZVNDUIZVLWMWNVOVLWMVMDEFZWNVOWM
      VLWQVMCDUJUKWNWQDVNSFVOVNDULVMDVNUMUNUOUPUQVAURUSUTVOBVPVBVCVDURVKVQAVRVB
      VEVOVLABVRVPVTWMWNVOVLUFWFWOWPVOWMWNLVLVOWMWNVLVOWMCVNEFZWNVLWMVOWRWMCVMS
      FVOWRVMCULCVMVNUJVFUKCVNDUMUOUPVGVHVIVJ $.
  $}

  ${
    $d A x y $.  $d B x y $.
    $( One set strictly dominates another iff an element in its ` kard `
       cardinality strictly dominates an element in the second set's ` kard `
       cardinality.  (Contributed by BTernaryTau, 6-Jul-2026.) $)
    kardsdom $p |- ( A ~< B <->
        E. x e. ( kard ` A ) E. y e. ( kard ` B ) x ~< y ) $=
      ( csdm wbr cv ckard cfv wrex wcel wa wex c0 wne cvv relsdom kardeq0 sylib
      cen brrelex1i necon2abii n0 brrelex2i 19.42v wi simpr a1i elkarden ancoms
      ensdomtr ensym sdomentr sylan2 stoic3 3expib jcad eximdv biimtrrid mpan2d
      syl2ani df-rex imbitrrdi ancld sylibr sylan com12 syl2an rexlimivv impbii
      mpd ) CDEFZAGZBGZEFZBDHIZJZACHIZJZVLVMVRKZVQLZAMZVSVLVTAMZWBVLVRNOZWCVLCP
      KZWDCDEQUAWEVRNCRUBSAVRUCSVLVTWAAVLVTVQVLVTVNVPKZVOLZBMZVQVLVTWFBMZWHVLVP
      NOZWIVLDPKZWJCDEQUDWKVPNDRUBSBVPUCSVTWILVTWFLZBMVLWHVTWFBUEVLWLWGBVLWLWFV
      OWLWFUFVLVTWFUGUHVTVLVMCTFZVNDTFZVOWFVMCUIZVNDUIZVLWMWNVOVLWMVMDEFZWNVOWM
      VLWQVMCDUKUJWNWQDVNTFVOVNDULVMDVNUMUNUOUPVAUQURUSUTVOBVPVBVCVDURVKVQAVRVB
      VEVOVLABVRVPVTWMWNVOVLUFWFWOWPVOWMWNLVLVOWMWNVLVOWMCVNEFZWNVLWMVOWRWMCVMT
      FVOWRVMCULCVMVNUKVFUJCVNDUMUOUPVGVHVIVJ $.
  $}

  ${
    $d A x y $.  $d B x y $.
    $( One set is equinumerous to another iff an element in its ` kard `
       cardinality is equinumerous to an element in the second set's ` kard `
       cardinality.  See ~ kardeng for a version with equality of cardinals.
       (Contributed by BTernaryTau, 7-Jul-2026.) $)
    kardexen $p |- ( A ~~ B <->
        E. x e. ( kard ` A ) E. y e. ( kard ` B ) x ~~ y ) $=
      ( cen wbr cv ckard wrex csdm wn wral cdom wa bren2 biancomi wcel elkarden
      cfv entr 2r19.29 kardsdom notbii ralnex2 bitr4i anbi2i karddom 2rexbii wi
      bitri bianbi 3imtr4i ensym sylan ancoms stoic3 3expib com12 syl2an impbii
      rexlimivv ) CDEFZAGZBGZEFZBDHSZIACHSZIZVCVDJFZKZBVFLAVGLZVCVDMFZBVFIAVGIZ
      NVJVLNZBVFIAVGIVBVHVJVLABVGVFUAVBVKVMVBCDMFZVKVMVBVOCDJFZKZNVOVKNCDOVQVKV
      OVQVIBVFIAVGIZKVKVPVRABCDUBUCVIABVGVFUDUEUFUJABCDUGUKPVEVNABVGVFVEVJVLVCV
      DOPUHULVEVBABVGVFVCVGQVCCEFZVDDEFZVEVBUIVDVFQVCCRVDDRVEVSVTNVBVEVSVTVBVEV
      SCVDEFZVTVBVSVEWAVSCVCEFVEWAVCCUMCVCVDTUNUOCVDDTUPUQURUSVAUT $.
  $}

  $( If two sets have equal nonzero ` card ` cardinalities, then they have
     equal ` kard ` cardinalities.  This theorem does not depend on the Axiom
     of Choice.  (Contributed by BTernaryTau, 3-Jul-2026.) $)
  kardcard2a $p |- ( ( ( card ` A ) = ( card ` B ) /\ ( card ` A ) =/= (/) )
      -> ( kard ` A ) = ( kard ` B ) ) $=
    ( ccrd cfv wceq c0 wne ckard cen wbr carden2a cdm wcel csn cres fvfundmfvn0
    wa wb wfun simpld kardeng syl adantl mpbird ) ACDZBCDEZUEFGZQAHDBHDEZABIJZA
    BKUGUHUIRZUFUGACLZMZUJUGULCANOSACPTABUKUAUBUCUD $.
  $( $j usage 'kardcard2a' avoids 'ax-ac' 'ax-ac2'; $)


  $( If two sets have equal ` kard ` cardinalities, then they have equal
     ` card ` cardinalities.  This theorem does not depend on the Axiom of
     Choice.  (Contributed by BTernaryTau, 3-Jul-2026.) $)
  kardcard2b $p |- ( ( kard ` A ) = ( kard ` B ) ->
      ( card ` A ) = ( card ` B ) ) $=
    ( cvv wcel ckard cfv wceq ccrd wi cen kardeng carden2b biimtrdi wn wa fvprc
    wbr c0 eqeq1d kardeq0 biimpi eqcoms anc2li adantr adantl eqtr4d pm2.61i
    syl6 ) ACDZAEFZBEFZGZAHFZBHFZGZIUIULABJQUOABCKABLMUINZULUPBCDNZOZUOUPULUQUP
    ULRUKGUQUPUJRUKAEPSUQUKRUKRGUQBTUAUBMUCURUMRUNUPUMRGUQAHPUDUQUNRGUPBHPUEUFU
    HUG $.
  $( $j usage 'kardcard2b' avoids 'ax-ac' 'ax-ac2'; $)

  $( Two numerable sets have equal ` kard ` cardinalities iff they have equal
     ` card ` cardinalities.  This theorem does not depend on the Axiom of
     Choice.  (Contributed by BTernaryTau, 3-Jul-2026.) $)
  kardcard2 $p |- ( ( A e. dom card /\ B e. dom card ) ->
      ( ( kard ` A ) = ( kard ` B ) <-> ( card ` A ) = ( card ` B ) ) ) $=
    ( ccrd cdm wcel wa ckard cfv wceq cen wbr wb kardeng adantr carden2 bitr4d
    ) ACDZEZBQEZFAGHBGHIZABJKZACHBCHIRTUALSABQMNABOP $.
  $( $j usage 'kardcard2' avoids 'ax-ac' 'ax-ac2'; $)

  $( The Axiom of Choice implies that two sets have equal ` kard `
     cardinalities iff they have equal ` card ` cardinalities.  (Contributed by
     BTernaryTau, 3-Jul-2026.) $)
  ackardcard $p |- ( CHOICE -> ( ( A e. V /\ B e. W ) ->
      ( ( kard ` A ) = ( kard ` B ) <-> ( card ` A ) = ( card ` B ) ) ) ) $=
    ( wac wcel wa ccrd cdm ckard cfv wceq wb acnum anim12d kardcard2 syl6 ) EAC
    FZBDFZGAHIZFZBTFZGAJKBJKLAHKBHKLMERUASUBACNBDNOABPQ $.
  $( $j usage 'ackardcard' avoids 'ax-ac' 'ax-ac2'; $)

  $( Two sets have equal ` kard ` cardinalities iff they have equal ` card `
     cardinalities.  This theorem depends on the Axiom of Choice.  (Contributed
     by BTernaryTau, 3-Jul-2026.) $)
  kardcard $p |- ( ( A e. V /\ B e. W ) ->
      ( ( kard ` A ) = ( kard ` B ) <-> ( card ` A ) = ( card ` B ) ) ) $=
    ( wac wcel wa ckard cfv wceq ccrd wb wi axac3 ackardcard ax-mp ) EACFBDFGAH
    IBHIJAKIBKIJLMNABCDOP $.

  ${
    $d A x $.
    $( The ` kard ` cardinal number of a finite ordinal is finite.
       (Contributed by BTernaryTau, 3-Jul-2026.) $)
    kardnnfi $p |- ( A e. _om -> ( kard ` A ) e. Fin ) $=
      ( vx com wcel crnk cfv csuc cr1 ckard cfn con0 wceq onrankid sylib eleq1d
      nnon ibir peano2 cen wbr r1fin 3syl cv cab cscott kardval wss breq1 elabg
      enrefnn mpbird scottssr1 syl eqsstrid ssfid ) ACDZAEFZGZHFZAIFZUPUQCDZURC
      DUSJDUPVAUPUQACUPAKDUQALAPAMNOQUQRURUAUBUPUTBUCZASTZBUDZUEZUSBAUFUPAVDDZV
      EUSUGUPVFAASTZAUJVCVGBACVBAASUHUIUKAVDULUMUNUO $.
  $}

  ${
    $d A x $.
    $( The ` kard ` cardinal number of a finite set is finite.  (Contributed by
       BTernaryTau, 3-Jul-2026.) $)
    kardfi $p |- ( A e. Fin -> ( kard ` A ) e. Fin ) $=
      ( vx cfn wcel ckard cfv cv cen wbr com wrex wa wex df-rex kardeng biimprd
      isfi wceq wi biimtrid kardnnfi eleq1a syl imp a1i sylan2d exlimdv pm2.43i
      ) ACDZAEFZCDZUIABGZHIZBJKZUIUKBAQUNULJDZUMLZBMUIUKUMBJNUIUPUKBUIUMUJULEFZ
      RZUOUKUIURUMAULCOPUOURLUKSUIUOURUKUOUQCDURUKSULUAUQCUJUBUCUDUEUFUGTTUH $.
  $}

  ${
    $d A x $.
    $( An upper bound on the rank of a ` kard ` cardinal.  (Contributed by
       BTernaryTau, 4-Jul-2026.) $)
    rankkardu $p |- ( rank ` ( kard ` A ) ) C_ suc ( rank ` A ) $=
      ( vx cvv wcel ckard cfv crnk csuc wss cv cen wbr cab cscott fveq2i enrefg
      kardval breq1 c0 wceq elabg mpbird rankscottu eqsstrid wn kardeq0 rankeq0
      syl fvex 0ss sseq1 mpbiri sylbi sylbir pm2.61i ) ACDZAEFZGFZAGFHZIZUPURBJ
      ZAKLZBMZNZGFZUSUQVDGBAQOUPAVCDZVEUSIUPVFAAKLZACPVBVGBACVAAAKRUAUBAVCUCUHU
      DUPUEUQSTZUTAUFVHURSTZUTUQAEUIUGVIUTSUSIUSUJURSUSUKULUMUNUO $.
  $}

  ${
    $d A x $.
    $( The Fundamental Theorem of Enumeration (see
~ https://sites.math.rutgers.edu/~~zeilberg/mamarim/mamarimPDF/enu.pdf ),
       extended to all sets.

       The expression ` U_ x e. A ( { x } X. B ) ` can be thought of as
       expressing an indexed disjoint union ` |_| x e. A B ` where each ` B `
       has its elements tagged with the set ` x ` that generated it.  See the
       comment directly before ~ undjudom for context on disjoint union as a
       representation of cardinal addition.

       This theorem is not limited to numerable sets, but it also does not
       depend on AC. See ~ 1enumen for a version that uses equinumerosity ,
       ~ 1enumcard for a version that uses the ` card ` function, and ~ 1enum
       for a version that uses an explicit sum of complex number 1s.

       (Contributed by BTernaryTau, 4-Jul-2026.) $)
    1enumkard $p |- ( A e. _V ->
        ( kard ` A ) = ( kard ` U_ x e. A ( { x } X. 1o ) ) ) $=
      ( cvv wcel csn c1o cxp ciun cen wbr ckard cfv wceq 1enumen kardenir syl
      cv ) BCDBABAQEFGHZIJBKLRKLMABNBROP $.
    $( $j usage '1enumkard' avoids 'ax-ac' 'ax-ac2'; $)
  $}


$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  G&ouml;del operations
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  $c Cnv2 $.  $( Second converse $)
  $c Cnv3 $.  $( Third converse $)
  $c ~F1 $.  $( First G&ouml;del operation $)
  $c ~F2 $.  $( Second G&ouml;del operation $)
  $c ~F3 $.  $( Third G&ouml;del operation $)
  $c ~F4 $.  $( Fourth G&ouml;del operation $)
  $c ~F5 $.  $( Fifth G&ouml;del operation $)
  $c ~F6 $.  $( Sixth G&ouml;del operation $)
  $c ~F7 $.  $( Seventh G&ouml;del operation $)
  $c ~F8 $.  $( Eighth G&ouml;del operation $)
  $c ~F $.  $( Combined G&ouml;del operations $)

  $( Extend the definition of a class to include the second converse
     function. $)
  ccnv2 $a class Cnv2 $.

  $( Extend the definition of a class to include the third converse
     function. $)
  ccnv3 $a class Cnv3 $.

  $( Extend the definition of a class to include the first G&ouml;del
     operation. $)
  cgdlop1 $a class ~F1 $.

  $( Extend the definition of a class to include the second G&ouml;del
     operation. $)
  cgdlop2 $a class ~F2 $.

  $( Extend the definition of a class to include the third G&ouml;del
     operation. $)
  cgdlop3 $a class ~F3 $.

  $( Extend the definition of a class to include the fourth G&ouml;del
     operation. $)
  cgdlop4 $a class ~F4 $.

  $( Extend the definition of a class to include the fifth G&ouml;del
     operation. $)
  cgdlop5 $a class ~F5 $.

  $( Extend the definition of a class to include the sixth G&ouml;del
     operation. $)
  cgdlop6 $a class ~F6 $.

  $( Extend the definition of a class to include the seventh G&ouml;del
     operation. $)
  cgdlop7 $a class ~F7 $.

  $( Extend the definition of a class to include the eighth G&ouml;del
     operation. $)
  cgdlop8 $a class ~F8 $.

  $( Extend the definition of a class to include the combined G&ouml;del
     operations. $)
  cgdlopc $a class ~F $.

  ${
    $d w x y z $.
    $( Define a function that returns the second converse of a set.  The second
       converse of a set takes all ordered triples in the set and rotates them
       so the last argument becomes the first argument.  Based on Definition
       14.1(1) of [TakeutiZaring] p. 143.  (Contributed by BTernaryTau,
       2-Sep-2026.) $)
    df-cnv2 $a |- Cnv2 = ( w e. _V |->
        { <. <. x , y >. , z >. | <. <. z , x >. , y >. e. w } ) $.
  $}

  ${
    $d w x y z $.
    $( Define a function that returns the third converse of a set.  The third
       converse of a set takes all ordered triples in the set and swaps the
       second and third arguments.  Based on Definition 14.1(2) of
       [TakeutiZaring] p. 143.  (Contributed by BTernaryTau, 2-Sep-2026.) $)
    df-cnv3 $a |- Cnv3 = ( w e. _V |->
        { <. <. x , y >. , z >. | <. <. x , z >. , y >. e. w } ) $.
  $}

  ${
    $d x y $.
    $( Define the first G&ouml;del operation.  This function takes two
       arguments and returns the unordered pair containing both (see ~ df-pr ).
       Based on the first case of Definition 14.2 of [TakeutiZaring] p. 144.
       (Contributed by BTernaryTau, 2-Sep-2026.) $)
    df-gdlop1 $a |- ~F1 = ( x e. _V , y e. _V |-> { x , y } ) $.
  $}

  ${
    $d x y $.
    $( Define the second G&ouml;del operation.  This function takes two
       arguments and returns the intersection of the first argument with the
       membership relation (see ~ df-in and ~ df-eprel ).  The second argument
       is ignored.  Based on the second case of Definition 14.2 of
       [TakeutiZaring] p. 144.  (Contributed by BTernaryTau, 2-Sep-2026.) $)
    df-gdlop2 $a |- ~F2 = ( x e. _V , y e. _V |-> ( x i^i _E ) ) $.
  $}

  ${
    $d x y $.
    $( Define the third G&ouml;del operation.  This function takes two
       arguments and returns the first argument minus the second argument (see
       ~ df-dif ).  Based on the third case of Definition 14.2 of
       [TakeutiZaring] p. 144.  (Contributed by BTernaryTau, 2-Sep-2026.) $)
    df-gdlop3 $a |- ~F3 = ( x e. _V , y e. _V |-> ( x \ y ) ) $.
  $}

  ${
    $d x y $.
    $( Define the fourth G&ouml;del operation.  This function takes two
       arguments and returns the first argument restricted to the second
       argument (see ~ df-res ).  Based on the fourth case of Definition 14.2
       of [TakeutiZaring] p. 144.  (Contributed by BTernaryTau, 2-Sep-2026.) $)
    df-gdlop4 $a |- ~F4 = ( x e. _V , y e. _V |-> ( x |` y ) ) $.
  $}

  ${
    $d x y $.
    $( Define the fifth G&ouml;del operation.  This function takes two
       arguments and returns the intersection of the first argument with the
       domain of the second argument (see ~ df-in and ~ df-dm ).  Based on the
       fifth case of Definition 14.2 of [TakeutiZaring] p. 144.  (Contributed
       by BTernaryTau, 2-Sep-2026.) $)
    df-gdlop5 $a |- ~F5 = ( x e. _V , y e. _V |-> ( x i^i dom y ) ) $.
  $}

  ${
    $d x y $.
    $( Define the sixth G&ouml;del operation.  This function takes two
       arguments and returns the intersection of the first argument with the
       converse of the second argument (see ~ df-in and ~ df-cnv ).  Based on
       the sixth case of Definition 14.2 of [TakeutiZaring] p. 144.
       (Contributed by BTernaryTau, 2-Sep-2026.) $)
    df-gdlop6 $a |- ~F6 = ( x e. _V , y e. _V |-> ( x i^i `' y ) ) $.
  $}

  ${
    $d x y $.
    $( Define the seventh G&ouml;del operation.  This function takes two
       arguments and returns the intersection of the first argument with the
       second converse of the second argument (see ~ df-in and ~ df-cnv2 ).
       Based on the seventh case of Definition 14.2 of [TakeutiZaring] p. 144.
       (Contributed by BTernaryTau, 2-Sep-2026.) $)
    df-gdlop7 $a |- ~F7 = ( x e. _V , y e. _V |-> ( x i^i ( Cnv2 ` y ) ) ) $.
  $}

  ${
    $d x y $.
    $( Define the eighth G&ouml;del operation.  This function takes two
       arguments and returns the intersection of the first argument with the
       third converse of the second argument (see ~ df-in and ~ df-cnv3 ).
       Based on the eighth case of Definition 14.2 of [TakeutiZaring] p. 144.
       (Contributed by BTernaryTau, 2-Sep-2026.) $)
    df-gdlop8 $a |- ~F8 = ( x e. _V , y e. _V |-> ( x i^i ( Cnv3 ` y ) ) ) $.
  $}

  ${
    $d n x y $.
    $( Define the combined G&ouml;del operations.  This function takes three
       arguments and uses the first to determine which of the eight G&ouml;del
       operations ~ df-gdlop1 through ~ df-gdlop8 to apply to the second and
       third arguments.  Based on Definition 14.2 of [TakeutiZaring] p. 144.
       (Contributed by BTernaryTau, 2-Sep-2026.) $)
    df-gdlopc $a |- ~F = ( n e. ( 9o \ { (/) } ) , x e. _V , y e. _V |->
        if ( n = 1o , ( ~F1 ` <. x , y >. ) ,
        if ( n = 2o , ( ~F2 ` <. x , y >. ) ,
        if ( n = 3o , ( ~F3 ` <. x , y >. ) ,
        if ( n = 4o , ( ~F4 ` <. x , y >. ) ,
        if ( n = 5o , ( ~F5 ` <. x , y >. ) ,
        if ( n = 6o , ( ~F6 ` <. x , y >. ) ,
        if ( n = 7o , ( ~F7 ` <. x , y >. ) ,
        ( ~F8 ` <. x , y >. ) ) ) ) ) ) ) ) ) $.
  $}

  ${
    $d ph x y $.  $d A x y $.  $d B x y $.
    gdlop1fv.1 $e |- ( ph -> A e. V ) $.
    gdlop1fv.2 $e |- ( ph -> B e. W ) $.
    $( The value of the first G&ouml;del operation.  (Contributed by
       BTernaryTau, 18-Oct-2026.) $)
    gdlop1fv $p |- ( ph -> ( ~F1 ` <. A , B >. ) = { A , B } ) $=
      ( vx vy cvv cv cpr cgdlop1 elexd wcel prex a1i wceq preq1 adantl preq2
      df-gdlop1 mpofvop2d ) AHIJJHKZIKZLZBCMBUELZBCLZJABDFNACEGNUHJOABCPQBUDRUG
      UFRABUDUESTCUERUHUGRACUEBUATHIUBUC $.
  $}

  ${
    $d ph x y $.  $d A x y $.  $d B x y $.
    gdlop2fv.1 $e |- ( ph -> A e. V ) $.
    gdlop2fv.2 $e |- ( ph -> B e. W ) $.
    $( The value of the second G&ouml;del operation.  (Contributed by
       BTernaryTau, 18-Oct-2026.) $)
    gdlop2fv $p |- ( ph -> ( ~F2 ` <. A , B >. ) = ( A i^i _E ) ) $=
      ( vx vy cvv cv cep cin cgdlop2 elexd wcel inex1g syl wceq ineq1 adantl wa
      eqidd df-gdlop2 mpofvop2d ) AHIJJHKZLMZBCNBLMZUHJABDFOACEGOABDPUHJPFBLDQR
      BUFSUHUGSABUFLTUAACIKSUBUHUCHIUDUE $.
  $}

  ${
    $d ph x y $.  $d A x y $.  $d B x y $.
    gdlop3fv.1 $e |- ( ph -> A e. V ) $.
    gdlop3fv.2 $e |- ( ph -> B e. W ) $.
    $( The value of the third G&ouml;del operation.  (Contributed by
       BTernaryTau, 18-Oct-2026.) $)
    gdlop3fv $p |- ( ph -> ( ~F3 ` <. A , B >. ) = ( A \ B ) ) $=
      ( vx vy cvv cdif cgdlop3 elexd difexd wceq difeq1 adantl difeq2 df-gdlop3
      cv mpofvop2d ) AHIJJHTZITZKZBCLBUCKZBCKZJABDFMACEGMABCDFNBUBOUEUDOABUBUCP
      QCUCOUFUEOACUCBRQHISUA $.
  $}

  ${
    $d ph x y $.  $d A x y $.  $d B x y $.
    gdlop4fv.1 $e |- ( ph -> A e. V ) $.
    gdlop4fv.2 $e |- ( ph -> B e. W ) $.
    $( The value of the fourth G&ouml;del operation.  (Contributed by
       BTernaryTau, 18-Oct-2026.) $)
    gdlop4fv $p |- ( ph -> ( ~F4 ` <. A , B >. ) = ( A |` B ) ) $=
      ( vx vy cvv cres cgdlop4 elexd resexd wceq reseq1 adantl reseq2 df-gdlop4
      cv mpofvop2d ) AHIJJHTZITZKZBCLBUCKZBCKZJABDFMACEGMABCDFNBUBOUEUDOABUBUCP
      QCUCOUFUEOACUCBRQHISUA $.
  $}

  ${
    $d ph x y $.  $d A x y $.  $d B x y $.
    gdlop5fv.1 $e |- ( ph -> A e. V ) $.
    gdlop5fv.2 $e |- ( ph -> B e. W ) $.
    $( The value of the fifth G&ouml;del operation.  (Contributed by
       BTernaryTau, 18-Oct-2026.) $)
    gdlop5fv $p |- ( ph -> ( ~F5 ` <. A , B >. ) = ( A i^i dom B ) ) $=
      ( vx vy cvv cv cdm cin cgdlop5 elexd wcel inex1g syl wceq adantl ineq2d
      ineq1 dmeq df-gdlop5 mpofvop2d ) AHIJJHKZIKZLZMZBCNBUHMZBCLZMZJABDFOACEGO
      ABDPULJPFBUKDQRBUFSUJUISABUFUHUBTCUGSZULUJSAUMUKUHBCUGUCUATHIUDUE $.
  $}

  ${
    $d ph x y $.  $d A x y $.  $d B x y $.
    gdlop6fv.1 $e |- ( ph -> A e. V ) $.
    gdlop6fv.2 $e |- ( ph -> B e. W ) $.
    $( The value of the sixth G&ouml;del operation.  (Contributed by
       BTernaryTau, 18-Oct-2026.) $)
    gdlop6fv $p |- ( ph -> ( ~F6 ` <. A , B >. ) = ( A i^i `' B ) ) $=
      ( vx vy cvv cv ccnv cin cgdlop6 elexd wcel inex1g syl wceq adantl ineq2d
      ineq1 cnveq df-gdlop6 mpofvop2d ) AHIJJHKZIKZLZMZBCNBUHMZBCLZMZJABDFOACEG
      OABDPULJPFBUKDQRBUFSUJUISABUFUHUBTCUGSZULUJSAUMUKUHBCUGUCUATHIUDUE $.
  $}

  ${
    $d ph x y $.  $d A x y $.  $d B x y $.
    gdlop7fv.1 $e |- ( ph -> A e. V ) $.
    gdlop7fv.2 $e |- ( ph -> B e. W ) $.
    $( The value of the seventh G&ouml;del operation.  (Contributed by
       BTernaryTau, 18-Oct-2026.) $)
    gdlop7fv $p |- ( ph -> ( ~F7 ` <. A , B >. ) = ( A i^i ( Cnv2 ` B ) ) ) $=
      ( vx vy cvv cv ccnv2 cfv cin cgdlop7 elexd wcel inex1g wceq adantl ineq2d
      syl ineq1 fveq2 df-gdlop7 mpofvop2d ) AHIJJHKZIKZLMZNZBCOBUINZBCLMZNZJABD
      FPACEGPABDQUMJQFBULDRUBBUGSUKUJSABUGUIUCTCUHSZUMUKSAUNULUIBCUHLUDUATHIUEU
      F $.
  $}

  ${
    $d ph x y $.  $d A x y $.  $d B x y $.
    gdlop8fv.1 $e |- ( ph -> A e. V ) $.
    gdlop8fv.2 $e |- ( ph -> B e. W ) $.
    $( The value of the eighth G&ouml;del operation.  (Contributed by
       BTernaryTau, 18-Oct-2026.) $)
    gdlop8fv $p |- ( ph -> ( ~F8 ` <. A , B >. ) = ( A i^i ( Cnv3 ` B ) ) ) $=
      ( vx vy cvv cv ccnv3 cfv cin cgdlop8 elexd wcel inex1g wceq adantl ineq2d
      syl ineq1 fveq2 df-gdlop8 mpofvop2d ) AHIJJHKZIKZLMZNZBCOBUINZBCLMZNZJABD
      FPACEGPABDQUMJQFBULDRUBBUGSUKUJSABUGUIUCTCUHSZUMUKSAUNULUIBCUHLUDUATHIUEU
      F $.
  $}

  ${
    gdlopcfvlem.1 $e |- A e. On $.
    gdlopcfvlem.2 $e |- B e. On $.
    gdlopcfvlem.3 $e |- A e. B $.
    $( Lemma for ~ gdlopcfv2 through ~ gdlopcfv8 .  (Contributed by
       BTernaryTau, 19-Oct-2026.) $)
    gdlopcfvlem $p |- ( ( ph /\ B = C ) -> if ( C = A , D , E ) = E ) $=
      ( wceq wa wn wne wss wcel con0 wb onelpss mp2an mpbi neeq2 mpbii iffalsed
      simpri nesym sylib adantl ) ACDJZKDBJZEFUHUILZAUHBDMZUJUHBCMZUKBCNZULBCOZ
      UMULKZIBPOCPOUNUOQGHBCRSTUDCDBUAUBBDUEUFUGUC $.
  $}

  ${
    $d ph n x y $.  $d A n x y $.  $d B n x y $.
    gdlopcfv1.1 $e |- ( ph -> A e. V ) $.
    gdlopcfv1.2 $e |- ( ph -> B e. W ) $.
    $( The value of the combined G&ouml;del operations function when its first
       argument is 1.  (Contributed by BTernaryTau, 19-Oct-2026.) $)
    gdlopcfv1 $p |- ( ph -> ( ~F ` <. 1o , A , B >. ) = { A , B } ) $=
      ( vn vx vy c1o cgdlopc cfv cop cgdlop1 c9o cvv cv wceq cif cpr c0 csn c2o
      cotp cdif cgdlop2 c3o cgdlop3 c4o cgdlop4 c5o cgdlop5 c6o cgdlop6 cgdlop7
      c7o cgdlop8 wcel 1olt9o df-1o suceldifsn0 a1i elexd fvexd wa eqcom bilani
      iftrued eqcomd opeq1 fveq2d adantl opeq2 df-gdlopc mpt3fvot2d gdlop1fv
      eqtrd ) AKBCUELMBCNZOMZBCUAAHIJPUBUCUFZQQHRZKSZIRZJRZNZOMZWBUDSWFUGMWBUHS
      WFUIMWBUJSWFUKMWBULSWFUMMWBUNSWFUOMWBUQSWFUPMWFURMTTTTTTZTZKBCLWGBWENZOMZ
      VTQKWAUSAKPUBUTVAVBVCABDFVDACEGVDAVSOVEAKWBSZVFZWIWGWMWCWGWHWLWCAKWBVGVHV
      IVJBWDSZWKWGSAWNWJWFOBWDWEVKVLVMCWESZVTWKSAWOVSWJOCWEBVNVLVMIJHVOVPABCDEF
      GVQVR $.
  $}

  ${
    $d ph n x y $.  $d A n x y $.  $d B n x y $.
    gdlopcfv2.1 $e |- ( ph -> A e. V ) $.
    gdlopcfv2.2 $e |- ( ph -> B e. W ) $.
    $( The value of the combined G&ouml;del operations function when its first
       argument is 2.  (Contributed by BTernaryTau, 19-Oct-2026.) $)
    gdlopcfv2 $p |- ( ph -> ( ~F ` <. 2o , A , B >. ) = ( A i^i _E ) ) $=
      ( vn vx vy c2o cgdlopc cfv cop cgdlop2 cvv cv c1o wceq cif cep cin c9o c0
      cotp csn cdif cgdlop1 c3o cgdlop3 c4o cgdlop4 c5o cgdlop5 c6o cgdlop6 c7o
      cgdlop7 cgdlop8 wcel 2olt9o df-2o suceldifsn0 a1i elexd fvexd wa 1on con0
      2on gdlopcfvlem eqcom bilani iftrued eqtr2d opeq1 fveq2d adantl df-gdlopc
      eqsucidi opeq2 mpt3fvot2d gdlop2fv eqtrd ) AKBCUELMBCNZOMZBUAUBAHIJUCUDUF
      UGZPPHQZRSIQZJQZNZUHMZWHKSZWKOMZWHUISWKUJMWHUKSWKULMWHUMSWKUNMWHUOSWKUPMW
      HUQSWKURMWKUSMTTTTTZTZTZKBCLWNBWJNZOMZWFPKWGUTAKUCRVAVBVCVDABDFVEACEGVEAW
      EOVFAKWHSZVGZWQWPWNARKWHWLWPVHVJRKVIVHVBVTVKXAWMWNWOWTWMAKWHVLVMVNVOBWISZ
      WSWNSAXBWRWKOBWIWJVPVQVRCWJSZWFWSSAXCWEWROCWJBWAVQVRIJHVSWBABCDEFGWCWD $.
  $}

  ${
    $d ph n x y $.  $d A n x y $.  $d B n x y $.
    gdlopcfv3.1 $e |- ( ph -> A e. V ) $.
    gdlopcfv3.2 $e |- ( ph -> B e. W ) $.
    $( The value of the combined G&ouml;del operations function when its first
       argument is 3.  (Contributed by BTernaryTau, 19-Oct-2026.) $)
    gdlopcfv3 $p |- ( ph -> ( ~F ` <. 3o , A , B >. ) = ( A \ B ) ) $=
      ( vn vx vy c3o cfv cop cgdlop3 cvv cv c1o wceq c2o cif cgdlopc c9o c0 csn
      cotp cdif cgdlop1 cgdlop2 c4o cgdlop4 c5o cgdlop5 c6o cgdlop6 c7o cgdlop7
      cgdlop8 wcel 3olt9o df-3o suceldifsn0 a1i elexd fvexd wa 1on 3on eqsucidi
      df-2o ontr1i gdlopcfvlem eqcom bilani iftrued 3eqtrrd opeq1 fveq2d adantl
      con0 2on opeq2 df-gdlopc mpt3fvot2d gdlop3fv eqtrd ) AKBCUEUALBCMZNLZBCUF
      AHIJUBUCUDUFZOOHPZQRIPZJPZMZUGLZWISRWLUHLZWIKRZWLNLZWIUIRWLUJLWIUKRWLULLW
      IUMRWLUNLWIUORWLUPLWLUQLTTTTZTZTZTZKBCUAWPBWKMZNLZWGOKWHURAKUBSUSUTVAVBAB
      DFVCACEGVCAWFNVDAKWIRZVEZWTWSWRWPAQKWIWMWSVFVGQSKVGQSVSVFVIVHSKVSVTUTVHZV
      JVKASKWIWNWRVTVGXEVKXDWOWPWQXCWOAKWIVLVMVNVOBWJRZXBWPRAXFXAWLNBWJWKVPVQVR
      CWKRZWGXBRAXGWFXANCWKBWAVQVRIJHWBWCABCDEFGWDWE $.
  $}

  ${
    $d ph n x y $.  $d A n x y $.  $d B n x y $.
    gdlopcfv4.1 $e |- ( ph -> A e. V ) $.
    gdlopcfv4.2 $e |- ( ph -> B e. W ) $.
    $( The value of the combined G&ouml;del operations function when its first
       argument is 4.  (Contributed by BTernaryTau, 19-Oct-2026.) $)
    gdlopcfv4 $p |- ( ph -> ( ~F ` <. 4o , A , B >. ) = ( A |` B ) ) $=
      ( vn vx vy c4o cfv cop cgdlop4 c1o wceq c2o c3o cif 4on cotp cgdlopc cres
      c9o c0 csn cvv cv cgdlop1 cgdlop2 cgdlop3 c5o cgdlop5 c6o cgdlop6 cgdlop7
      cdif c7o cgdlop8 wcel 4olt9o df-4o suceldifsn0 a1i elexd fvexd con0 df-3o
      wa 2on eqsucidi 3on ontr1i gdlopcfvlem eqcom bilani iftrued 3eqtrrd df-2o
      1on eqtr4d opeq1 fveq2d adantl opeq2 df-gdlopc mpt3fvot2d gdlop4fv eqtrd
      ) AKBCUAUBLBCMZNLZBCUCAHIJUDUEUFUQZUGUGHUHZOPIUHZJUHZMZUILZWMQPWPUJLZWMRP
      WPUKLZWMKPZWPNLZWMULPWPUMLWMUNPWPUOLWMURPWPUPLWPUSLSSSZSZSZSZSZKBCUBXABWO
      MZNLZWKUGKWLUTAKUDRVAVBVCVDABDFVEACEGVEAWJNVFAKWMPZVIZXAXEXFXJXEXDXCXAAQK
      WMWRXDVJTQRKTQRVGVJVHVKZRKVGVLVBVKZVMVNARKWMWSXCVLTXLVNXJWTXAXBXIWTAKWMVO
      VPVQVRAOKWMWQXEVTTORKTOQRVLOQVGVTVSVKXKVMXLVMVNWABWNPZXHXAPAXMXGWPNBWNWOW
      BWCWDCWOPZWKXHPAXNWJXGNCWOBWEWCWDIJHWFWGABCDEFGWHWI $.
  $}

  ${
    $d ph n x y $.  $d A n x y $.  $d B n x y $.
    gdlopcfv5.1 $e |- ( ph -> A e. V ) $.
    gdlopcfv5.2 $e |- ( ph -> B e. W ) $.
    $( The value of the combined G&ouml;del operations function when its first
       argument is 5.  (Contributed by BTernaryTau, 19-Oct-2026.) $)
    gdlopcfv5 $p |- ( ph -> ( ~F ` <. 5o , A , B >. ) = ( A i^i dom B ) ) $=
      ( c5o cfv cgdlop5 c1o wceq c2o c3o c4o cif 5on con0 eqsucidi gdlopcfvlem
      vn vx vy cotp cgdlopc cop cdm cin c9o c0 csn cdif cgdlop1 cgdlop2 cgdlop3
      cvv cgdlop4 c6o cgdlop6 c7o cgdlop7 cgdlop8 wcel 5olt9o df-5o suceldifsn0
      cv a1i elexd fvexd 2on df-3o 3on df-4o 4on ontr1i 1on df-2o eqcom iftrued
      wa bilani 3eqtrrd 3eqtr4rd opeq1 fveq2d adantl opeq2 df-gdlopc mpt3fvot2d
      gdlop5fv eqtrd ) AHBCUDUEIBCUFZJIZBCUGUHAUAUBUCUIUJUKULZUPUPUAVGZKLUBVGZU
      CVGZUFZUMIZWPMLWSUNIZWPNLWSUOIZWPOLWSUQIZWPHLZWSJIZWPURLWSUSIWPUTLWSVAIWS
      VBIPPZPZPZPZPZPZHBCUEXEBWRUFZJIZWNUPHWOVCAHUIOVDVEVFVHABDFVIACEGVIAWMJVJA
      HWPLZWAZXJXIXKXEAMHWPXAXIVKQMNHQMNRVKVLSNOHQNORVMVNSOHRVOVESZVPZVPZTAKHWP
      WTXJVQQKMHQKMRVQVRSXRVPTXOXIXHXGXEANHWPXBXHVMQXQTAOHWPXCXGVOQXPTXOXDXEXFX
      NXDAHWPVSWBVTWCWDBWQLZXMXELAXSXLWSJBWQWRWEWFWGCWRLZWNXMLAXTWMXLJCWRBWHWFW
      GUBUCUAWIWJABCDEFGWKWL $.
  $}

  ${
    $d ph n x y $.  $d A n x y $.  $d B n x y $.
    gdlopcfv6.1 $e |- ( ph -> A e. V ) $.
    gdlopcfv6.2 $e |- ( ph -> B e. W ) $.
    $( The value of the combined G&ouml;del operations function when its first
       argument is 6.  (Contributed by BTernaryTau, 19-Oct-2026.) $)
    gdlopcfv6 $p |- ( ph -> ( ~F ` <. 6o , A , B >. ) = ( A i^i `' B ) ) $=
      ( c6o cfv cgdlop6 wceq c2o c3o c4o c5o cif 6on con0 eqsucidi gdlopcfvlem
      vn vx vy cotp cgdlopc cop ccnv cin c9o c0 csn cdif cvv cv cgdlop1 cgdlop2
      c1o cgdlop3 cgdlop4 cgdlop5 cgdlop7 cgdlop8 wcel 6olt9o df-6o suceldifsn0
      c7o a1i elexd fvexd 3on df-4o 4on df-5o 5on ontr1i 2on df-3o eqcom bilani
      wa iftrued 3eqtrrd 3eqtr4rd 1on df-2o eqtr4d opeq1 fveq2d opeq2 df-gdlopc
      adantl mpt3fvot2d gdlop6fv eqtrd ) AHBCUDUEIBCUFZJIZBCUGUHAUAUBUCUIUJUKUL
      ZUMUMUAUNZUQKUBUNZUCUNZUFZUOIZWSLKXBUPIZWSMKXBURIZWSNKXBUSIZWSOKXBUTIZWSH
      KZXBJIZWSVGKXBVAIXBVBIPZPZPZPZPZPZPZHBCUEXIBXAUFZJIZWQUMHWRVCAHUIOVDVEVFV
      HABDFVIACEGVIAWPJVJAHWSKZWAZXIXOXPXTXNXMXOXIAMHWSXEXMVKQMNHQMNRVKVLSNOHQN
      ORVMVNSOHRVOVESZVPZVPZTALHWSXDXNVQQLMHQLMRVQVRSYCVPZTXTXMXLXKXIANHWSXFXLV
      MQYBTAOHWSXGXKVOQYATXTXHXIXJXSXHAHWSVSVTWBWCWDAUQHWSXCXOWEQUQLHQUQLRWEWFS
      YDVPTWGBWTKZXRXIKAYEXQXBJBWTXAWHWIWLCXAKZWQXRKAYFWPXQJCXABWJWIWLUBUCUAWKW
      MABCDEFGWNWO $.
  $}

  ${
    $d ph n x y $.  $d A n x y $.  $d B n x y $.
    gdlopcfv7.1 $e |- ( ph -> A e. V ) $.
    gdlopcfv7.2 $e |- ( ph -> B e. W ) $.
    $( The value of the combined G&ouml;del operations function when its first
       argument is 7.  (Contributed by BTernaryTau, 19-Oct-2026.) $)
    gdlopcfv7 $p |- ( ph ->
        ( ~F ` <. 7o , A , B >. ) = ( A i^i ( Cnv2 ` B ) ) ) $=
      ( c7o cfv cgdlop7 wceq c2o c3o c4o c5o c6o cif 7on con0 eqsucidi vn vx vy
      cotp cgdlopc cop ccnv2 cin c9o c0 csn cdif cvv cv cgdlop1 cgdlop2 cgdlop3
      cgdlop4 cgdlop5 cgdlop6 cgdlop8 wcel 7olt9o df-7o suceldifsn0 elexd fvexd
      c1o a1i wa 2on df-3o 3on df-4o 4on df-5o 5on df-6o 6on ontr1i gdlopcfvlem
      1on df-2o eqcom bilani iftrued 3eqtrrd 3eqtr4rd opeq1 fveq2d adantl opeq2
      df-gdlopc mpt3fvot2d gdlop7fv eqtrd ) AHBCUDUEIBCUFZJIZBCUGIUHAUAUBUCUIUJ
      UKULZUMUMUAUNZVHKUBUNZUCUNZUFZUOIZWTLKXCUPIZWTMKXCUQIZWTNKXCURIZWTOKXCUSI
      ZWTPKXCUTIZWTHKZXCJIZXCVAIZQZQZQZQZQZQZQZHBCUEXKBXBUFZJIZWRUMHWSVBAHUIPVC
      VDVEVIABDFVFACEGVFAWQJVGAHWTKZVJZXRXQXSXKALHWTXEXQVKRLMHRLMSVKVLTMNHRMNSV
      MVNTNOHRNOSVOVPTOPHROPSVQVRTPHSVSVDTZVTZVTZVTZVTZWAAVHHWTXDXRWBRVHLHRVHLS
      WBWCTYHVTWAYCXPXOXQXKANHWTXGXOVORYFWAAMHWTXFXPVMRYGWAYCXOXNXMXKAOHWTXHXNV
      QRYEWAAPHWTXIXMVSRYDWAYCXJXKXLYBXJAHWTWDWEWFWGWHWHBXAKZYAXKKAYIXTXCJBXAXB
      WIWJWKCXBKZWRYAKAYJWQXTJCXBBWLWJWKUBUCUAWMWNABCDEFGWOWP $.
  $}

  ${
    $d ph n x y $.  $d A n x y $.  $d B n x y $.
    gdlopcfv8.1 $e |- ( ph -> A e. V ) $.
    gdlopcfv8.2 $e |- ( ph -> B e. W ) $.
    $( The value of the combined G&ouml;del operations function when its first
       argument is 8.  (Contributed by BTernaryTau, 19-Oct-2026.) $)
    gdlopcfv8 $p |- ( ph ->
        ( ~F ` <. 8o , A , B >. ) = ( A i^i ( Cnv3 ` B ) ) ) $=
      ( c8o cfv cgdlop8 wceq c2o c3o c4o c5o cif 8on con0 eqsucidi gdlopcfvlem
      vn vx vy cotp cgdlopc cop ccnv3 cin c9o c0 csn cvv cv c1o cgdlop1 cgdlop2
      cdif cgdlop3 cgdlop4 cgdlop5 c6o cgdlop6 cgdlop7 8olt9o df-8o suceldifsn0
      c7o wcel a1i elexd fvexd wa 2on df-3o 3on df-4o 4on df-5o 5on df-6o df-7o
      6on 7on ontr1i df-2o 3eqtrrd 3eqtr4rd opeq1 fveq2d adantl opeq2 df-gdlopc
      1on mpt3fvot2d gdlop8fv eqtrd ) AHBCUDUEIBCUFZJIZBCUGIUHAUAUBUCUIUJUKUQZU
      LULUAUMZUNKUBUMZUCUMZUFZUOIZWTLKXCUPIZWTMKXCURIZWTNKXCUSIZWTOKXCUTIZWTVAK
      XCVBIZWTVGKXCVCIZXCJIZPZPZPZPZPZPZPZHBCUEXKBXBUFZJIZWRULHWSVHAHUIVGVDVEVF
      VIABDFVJACEGVJAWQJVKAHWTKVLZXQXPXRXKALHWTXEXPVMQLMHQLMRVMVNSMNHQMNRVOVPSN
      OHQNORVQVRSOVAHQOVARVSVTSVAVGHQVAVGRWBWASVGHRWCVESZWDZWDZWDZWDZWDZTAUNHWT
      XDXQWMQUNLHQUNLRWMWESYGWDTYAXOXNXPXKANHWTXGXNVQQYETAMHWTXFXOVOQYFTYAXNXMX
      LXKAOHWTXHXMVSQYDTAVAHWTXIXLWBQYCTAVGHWTXJXKWCQYBTWFWGWGBXAKZXTXKKAYHXSXC
      JBXAXBWHWIWJCXBKZWRXTKAYIWQXSJCXBBWKWIWJUBUCUAWLWNABCDEFGWOWP $.
  $}

  ${
    gldopcgt1sslem.1 $e |- ( ph ->
        ( N e. S \/ ( ~F ` <. N , A , B >. ) C_ A ) ) $.
    gldopcgt1sslem.2 $e |- ( ph -> ( ~F ` <. P , A , B >. ) = C ) $.
    gldopcgt1sslem.3 $e |- C C_ A $.
    gldopcgt1sslem.4 $e |- S = suc P $.
    $( Lemma for ~ gldopcgt1ss .  (Contributed by BTernaryTau, 7-Nov-2026.) $)
    gldopcgt1sslem $p |- ( ph -> ( N e. P \/ ( ~F ` <. N , A , B >. ) C_ A ) )
        $=
      ( wcel cotp cgdlopc cfv wss wo wceq csuc elsuci eleq2s wa oteq1 sylan9eqr
      fveq2d eqsstrdi ex orim2d syl5 wi olc a1i mpjaod ) AGFLZGELZGBCMZNOZBPZQZ
      URUNUOGERZQZAUSVAGESFGETKUAAUTURUOAUTURAUTUBUQDBUTAUQEBCMZNODUTUPVBNGEBCU
      CUEIUDJUFUGUHUIURUSUJAURUOUKULHUM $.
  $}

  ${
    gldopcgt1ss.1 $e |- ( ph -> 1o e. N ) $.
    gldopcgt1ss.2 $e |- ( ph -> N e. 9o ) $.
    gldopcgt1ss.3 $e |- ( ph -> A e. V ) $.
    gldopcgt1ss.4 $e |- ( ph -> B e. W ) $.
    $( The value of the combined G&ouml;del operations function is a subset of
       its second argument when its first argument is greater than 1.
       (Contributed by BTernaryTau, 7-Nov-2026.) $)
    gldopcgt1ss $p |- ( ph -> ( ~F ` <. N , A , B >. ) C_ A ) $=
      ( c2o wcel cfv cep cin c3o c4o inss1 gldopcgt1sslem c1o cotp cgdlopc cdif
      wss cres c5o cdm c6o ccnv c7o ccnv2 ccnv3 gdlopcfv8 df-9o gdlopcfv7 df-8o
      c8o gdlopcfv6 df-7o gdlopcfv5 df-6o gdlopcfv4 resss df-5o gdlopcfv3 difss
      c9o orcd df-4o gdlopcfv2 df-3o csuc wn con0 wa onnbtwn ax-mp imnani df-2o
      1on syl eleq2i sylnibr orcnd ) ADKLZDBCUAUBMBUDZABCBNOKPDABCBCUCPQDABCBCU
      EQUFDABCBCUGZOUFUHDABCBCUIZOUHUJDABCBCUKMZOUJUQDABCBCULMZOUQVGDADVGLWFHVH
      ABCEFIJUMBWJRUNSABCEFIJUOBWIRUPSABCEFIJURBWHRUSSABCEFIJUTBWGRVASABCEFIJVB
      BCVCVDSABCEFIJVEBCVFVISABCEFIJVJBNRVKSADTVLZLZWEATDLZWLVMGWMWLTVNLWMWLVOV
      MVTTDVPVQVRWAKWKDVSWBWCWD $.
  $}


$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  The constructible universe
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  $c LexOrd $.  $( Lexicographical ordering of ` On X. On ` $)
  $c _R0 $.  $( Set-like well-ordering of ` On X. On ` $)
  $c _J0 $.  $( Order isomorphism from ` On X. On ` to ` On ` $)
  $c _J $.  $( Order isomorphism from ` ( On X. On ) X. 9o ` to ` On ` $)
  $c _K1 $.  $( First argument of the ` _J ` function $)
  $c _K2 $.  $( Second argument of the ` _J ` function $)
  $c _K3 $.  $( Third argument of the ` _J ` function $)
  $c _FL $.  $( Constructible sets function $)
  $c _L $.  $( Class of constructible sets $)
  $c OdL $.  $( Order of a constructible set $)

  $( Extend the definition of a class to include the lexicographical ordering
     of ` On X. On ` . $)
  clexo $a class LexOrd $.

  $( Extend the definition of a class to include a set-like well-ordering of
     ` On X. On ` . $)
  cr0 $a class _R0 $.

  $( Extend the definition of a class to include the ` _R0 ` order isomorphism
     from ` On X. On ` to ` On ` . $)
  ccj0 $a class _J0 $.

  $( Extend the definition of a class to include an order isomorphism from
     ` ( On X. On ) X. 9o ` to ` On ` . $)
  cj $a class _J $.

  $( Extend the definition of a class to include the first argument of the
     ` _J ` function. $)
  ck1 $a class _K1 $.

  $( Extend the definition of a class to include the second argument of the
     ` _J ` function. $)
  ck2 $a class _K2 $.

  $( Extend the definition of a class to include the third argument of the
     ` _J ` function. $)
  ck3 $a class _K3 $.

  $( Extend the definition of a class to include the constructible sets
     function. $)
  cfnl $a class _FL $.

  $( Extend the definition of a class to include the class of all constructible
     sets. $)
  cl $a class _L $.

  $( Extend the definition of a class to include the order of a constructible
     set function. $)
  codl $a class OdL $.

  ${
    $d x y $.
    $( Define the lexicographical ordering of ` On X. On ` .  Based on
       Definition 7.55 of [TakeutiZaring] p. 54.  (Contributed by BTernaryTau,
       2-Sep-2026.) $)
    df-lexo $a |- LexOrd = { <. x , y >. | ( ( x e. ( On X. On ) /\
        y e. ( On X. On ) ) /\ ( ( 1st ` x ) e. ( 1st ` y ) \/
        ( ( 1st ` x ) = ( 1st ` y ) /\ ( 2nd ` x ) e. ( 2nd ` y ) ) ) ) } $.
  $}

  ${
    $d x y $.
    $( Define a particular set-like well-ordering of ` On X. On ` using the
       lexicographical ordering ` LexOrd ` .  Based on Definition 7.57 of
       [TakeutiZaring] p. 54.  See ~ r0weseon for a proof that this relation is
       a set-like well-order.  (Contributed by BTernaryTau, 2-Sep-2026.) $)
    df-r0 $a |- _R0 = { <. x , y >. | ( ( x e. ( On X. On ) /\
        y e. ( On X. On ) ) /\
        ( ( ( 1st ` x ) u. ( 2nd ` x ) ) e. ( ( 1st ` y ) u. ( 2nd ` y ) ) \/
        ( ( ( 1st ` x ) u. ( 2nd ` x ) ) = ( ( 1st ` y ) u. ( 2nd ` y ) ) /\
        x LexOrd y ) ) ) } $.
  $}

  $( Define the ` _R0 ` order isomorphism of ` On X. On ` onto ` On ` .
     Equivalent to Definition 7.59 of [TakeutiZaring] p. 55 (see ~ j0iso ).
     (Contributed by BTernaryTau, 2-Sep-2026.) $)
  df-j0 $a |- _J0 = `' OrdIso ( _R0 , ( On X. On ) ) $.

  ${
    $d n x y $.
    $( Define an order isomorphism from ` ( On X. On ) X. 9o ` to ` On ` .
       Based on Definition 15.2 of [TakeutiZaring] p. 155.  (Contributed by
       BTernaryTau, 2-Sep-2026.) $)
    df-j $a |- _J = ( x e. On , y e. On , n e. 9o |->
        ( ( 9o .o ( _J0 ` <. x , y >. ) ) +o n ) ) $.
  $}

  ${
    $d n x y z $.
    $( Define a function that takes an ordinal and returns the first argument
       of the ordered triple ` <. x , y , n >. ` such that the ordinal equals
       ` ( J `` <. x , y , n >. ) ` .  Based on the first case of Definition
       15.7 of [TakeutiZaring] p. 156.  (Contributed by BTernaryTau,
       2-Sep-2026.) $)
    df-k1 $a |- _K1 = { <. z , x >. |
        ( x e. On /\ E. n e. 9o E. y e. On z = ( _J ` <. x , y , n >. ) ) } $.
  $}

  ${
    $d n x y z $.
    $( Define a function that takes an ordinal and returns the second argument
       of the ordered triple ` <. x , y , n >. ` such that the ordinal equals
       ` ( J `` <. x , y , n >. ) ` .  Based on the second case of Definition
       15.7 of [TakeutiZaring] p. 156.  (Contributed by BTernaryTau,
       2-Sep-2026.) $)
    df-k2 $a |- _K2 = { <. z , y >. |
        ( y e. On /\ E. n e. 9o E. x e. On z = ( _J ` <. x , y , n >. ) ) } $.
  $}

  ${
    $d n x y z $.
    $( Define a function that takes an ordinal and returns the third argument
       of the ordered triple ` <. x , y , n >. ` such that the ordinal equals
       ` ( J `` <. x , y , n >. ) ` .  Based on the third case of Definition
       15.7 of [TakeutiZaring] p. 156.  (Contributed by BTernaryTau,
       2-Sep-2026.) $)
    df-k3 $a |- _K3 = { <. z , n >. |
        ( n e. 9o /\ E. x e. On E. y e. On z = ( _J ` <. x , y , n >. ) ) } $.
  $}

  $( Define a function whose range contains all and only the constructible
     sets.  Based on Definition 15.13 of [TakeutiZaring] p. 158.  (Contributed
     by BTernaryTau, 3-Sep-2026.) $)
  df-fnl $a |- _FL = recs ( ( x e. _V |-> if ( ( _K3 ` dom x ) = (/) , ran x ,
      ( ~F ` <. ( _K3 ` dom x ) , ( x ` ( _K1 ` dom x ) ) ,
      ( x ` ( _K2 ` dom x ) ) >. ) ) ) ) $.

  $( Define the class of all constructible sets.  Definition 15.15 of
     [TakeutiZaring] p. 158.  (Contributed by BTernaryTau, 3-Sep-2026.) $)
  df-l $a |- _L = ( _FL " On ) $.

  ${
    $d x y $.
    $( Define the order function on the class of constructible sets.  This
       function takes a constructible set and returns the least ordinal at
       which that set is the value of the constructible sets function ` _FL `
       (see ~ df-fnl ).  This ordinal is the first stage at which the set is
       constructed and is referred to as the order of that set.  Based on
       Definition 15.18(1) of [TakeutiZaring] p. 159.  (Contributed by
       BTernaryTau, 24-Nov-2026.) $)
    df-odl $a |- OdL = ( x e. _L |-> |^| { y e. On | ( _FL ` y ) = x } ) $.
  $}

  ${
    $d x y $.
    $( Lexicographical order is a well-ordering of ` On X. On ` .  Part of
       Proposition 7.56(1) of [TakeutiZaring] p. 54.  Unlike ` _R0 ` , this
       order is _not_ set-like, as the preimage of ` <. 1o , (/) >. ` is the
       proper class ` ( { (/) } X. On ) ` .  This theorem is ~ leweon expressed
       using ` LexOrd ` .  (Contributed by BTernaryTau, 19-Sep-2026.) $)
    lexoweon $p |- LexOrd We ( On X. On ) $=
      ( vx vy clexo df-lexo leweon ) ABCABDE $.
  $}

  ${
    $d ph x y $.  $d A x y $.  $d B x y $.  $d C x y $.  $d D x y $.
    brlexod.1 $e |- ( ph -> A e. On ) $.
    brlexod.2 $e |- ( ph -> B e. On ) $.
    brlexod.3 $e |- ( ph -> C e. On ) $.
    brlexod.4 $e |- ( ph -> D e. On ) $.
    $( Condition for two ordered pairs to be related by ` LexOrd ` .
       (Contributed by BTernaryTau, 20-Sep-2026.) $)
    brlexod $p |- ( ph -> ( <. A , B >. LexOrd <. C , D >. <->
        ( A e. C \/ ( A = C /\ B e. D ) ) ) ) $=
      ( vx vy con0 wcel wa wceq c1st cfv c2nd fveq2 syl2anc cop wbr cxp opelxpd
      clexo wo jca df-lexo a1i op1stg sylan9eqr adantrr adantrl eleq12d eqeq12d
      cv copab op2ndg anbi12d orbi12d brab2d mpbirand ) ABCUAZDEUAZUEUBVCLLUCZM
      ZVDVEMZNBDMZBDOZCEMZNZUFZAVFVGABCLLFGUDADELLHIUDUGAJUPZPQZKUPZPQZMZVNVPOZ
      VMRQZVORQZMZNZUFZVLJKVCVDUEVEVEUEVMVEMVOVEMNWCNJKUQOAJKUHUIAVMVCOZVOVDOZN
      NZVQVHWBVKWFVNBVPDAWDVNBOWEWDAVNVCPQZBVMVCPSABLMZCLMZWGBOFGBCLLUJTUKULZAW
      EVPDOWDWEAVPVDPQZDVOVDPSADLMZELMZWKDOHIDELLUJTUKUMZUNWFVRVIWAVJWFVNBVPDWJ
      WNUOWFVSCVTEAWDVSCOWEWDAVSVCRQZCVMVCRSAWHWIWOCOFGBCLLURTUKULAWEVTEOWDWEAV
      TVDRQZEVOVDRSAWLWMWPEOHIDELLURTUKUMUNUSUTVAVB $.
  $}

  ${
    $d w x y z $.
    $( ` _R0 ` is a set-like well-ordering of ` On X. On ` .  Part of
       Proposition 7.58 of [TakeutiZaring] p. 54.  This theorem is ~ r0weon
       expressed using ` _R0 ` .  (Contributed by BTernaryTau, 19-Sep-2026.) $)
    r0weseon $p |- ( _R0 We ( On X. On ) /\ _R0 Se ( On X. On ) ) $=
      ( vx vy vz vw cr0 clexo df-lexo df-r0 r0weon ) ABCDEFABGCDHI $.
  $}

  ${
    $d ph x y $.  $d A x y $.  $d B x y $.  $d C x y $.  $d D x y $.
    brr0d.1 $e |- ( ph -> A e. On ) $.
    brr0d.2 $e |- ( ph -> B e. On ) $.
    brr0d.3 $e |- ( ph -> C e. On ) $.
    brr0d.4 $e |- ( ph -> D e. On ) $.
    $( Condition for two ordered pairs to be related by ` _R0 ` .  (Contributed
       by BTernaryTau, 19-Sep-2026.) $)
    brr0d $p |- ( ph -> ( <. A , B >. _R0 <. C , D >. <->
        ( ( A u. B ) e. ( C u. D ) \/ ( ( A u. B ) = ( C u. D ) /\
        <. A , B >. LexOrd <. C , D >. ) ) ) ) $=
      ( vx vy con0 wcel wa cun wceq c1st cfv c2nd fveq2 cop cr0 wbr cxp opelxpd
      clexo wo jca cv copab a1i op1stg syl2anc sylan9eqr op2ndg uneq12d adantrr
      adantrl eleq12d eqeq12d wb breq12 adantl anbi12d orbi12d brab2d mpbirand
      df-r0 ) ABCUAZDEUAZUBUCVILLUDZMZVJVKMZNBCOZDEOZMZVNVOPZVIVJUFUCZNZUGZAVLV
      MABCLLFGUEADELLHIUEUHAJUIZQRZWASRZOZKUIZQRZWESRZOZMZWDWHPZWAWEUFUCZNZUGZV
      TJKVIVJUBVKVKUBWAVKMWEVKMNWMNJKUJPAJKVHUKAWAVIPZWEVJPZNZNZWIVPWLVSWQWDVNW
      HVOAWNWDVNPWOAWNNWBBWCCWNAWBVIQRZBWAVIQTABLMZCLMZWRBPFGBCLLULUMUNWNAWCVIS
      RZCWAVISTAWSWTXACPFGBCLLUOUMUNUPUQZAWOWHVOPWNAWONWFDWGEWOAWFVJQRZDWEVJQTA
      DLMZELMZXCDPHIDELLULUMUNWOAWGVJSRZEWEVJSTAXDXEXFEPHIDELLUOUMUNUPURZUSWQWJ
      VQWKVRWQWDVNWHVOXBXGUTWPWKVRVAAWAVIWEVJUFVBVCVDVEVFVG $.
  $}

  ${
    $d x y $.
    $( The domain of ` _R0 ` is a subset of ` On X. On ` .  (Contributed by
       BTernaryTau, 22-Sep-2026.) $)
    dmr0ss $p |- dom _R0 C_ ( On X. On ) $=
      ( vx vy cr0 cdm cv con0 cxp wcel wa c1st cfv c2nd cun wceq clexo wo copab
      wbr df-r0 simpll pm4.71ri opabbii eqtri dmeqi dmopabss eqsstri ) CDAEZFFG
      ZHZUIBEZUHHZIUGJKUGLKMZUJJKUJLKMZHULUMNUGUJORIPZIZIZABQZDUHCUQCUOABQUQABS
      UOUPABUOUIUIUKUNTUAUBUCUDUOABUHUEUF $.
  $}

  ${
    r0maxss.1 $e |- ( ph -> A e. On ) $.
    r0maxss.2 $e |- ( ph -> B e. On ) $.
    r0maxss.3 $e |- ( ph -> C e. On ) $.
    r0maxss.4 $e |- ( ph -> D e. On ) $.
    r0maxss.5 $e |- ( ph -> <. A , B >. _R0 <. C , D >. ) $.
    $( If two ordered pairs are related by ` _R0 ` , then the maximum of the
       first pair is less than or equal to the maximum of the second pair.
       (The union of two ordinals is proven to be their maximum in
       ~ ordunmax .)  (Contributed by BTernaryTau, 22-Sep-2026.) $)
    r0maxss $p |- ( ph -> ( A u. B ) C_ ( C u. D ) ) $=
      ( cun wss wcel wceq wo cop wbr con0 onun2 syl2anc clexo brr0d mpbid simpl
      wa cr0 orim2i syl wb onsseleq mpbird ) ABCKZDEKZLZULUMMZULUMNZOZAUOUPBCPZ
      DEPZUAQZUEZOZUQAURUSUFQVBJABCDEFGHIUBUCVAUPUOUPUTUDUGUHAULRMZUMRMZUNUQUIA
      BRMCRMVCFGBCSTADRMERMVDHIDESTULUMUJTUK $.
  $}

  $( ` _J0 ` is the ` _R0 ` order isomorphism of ` On X. On ` onto ` On ` .
     Definition 7.59 of [TakeutiZaring] p. 55.  This isomorphism is unique by
     ~ weisoeq and ~ r0weseon .  (Contributed by BTernaryTau, 19-Sep-2026.) $)
  j0iso $p |- _J0 Isom _R0 , _E ( ( On X. On ) , On ) $=
    ( con0 cxp cr0 cep ccj0 wiso coi ccnv wwe wse wa r0weseon cvv wcel wn onprc
    wo xpexr pm1.2 syl mto eqid ordtypeon mp3an3 isocnv mp2b df-j0 isoeq1 ax-mp
    wceq wb mpbir ) AABZACDEFZUMACDUMCGZHZFZUMCIZUMCJZKAUMDCUOFZUQLURUSUMMNZOUT
    VAAMNZPVAVBVBQVBAAMRVBSTUAUMCUOUOUBUCUDAUMDCUOUEUFEUPUJUNUQUKUGUMACDUPEUHUI
    UL $.

  $( Function values of ` _J0 ` are ordinals.  (Contributed by BTernaryTau,
     25-Nov-2026.) $)
  j0on $p |- ( _J0 ` A ) e. On $=
    ( con0 cxp ccj0 cr0 cep wiso wf1o wf j0iso isof1o f1of mp2b 0elon f0cli ) B
    BCZBADPBEFDGPBDHPBDIJPBEFDKPBDLMNO $.

  ${
    $d x y z $.  $d F y z $.
    j00smo.1 $e |- F = ( x e. On |-> ( _J0 ` <. (/) , x >. ) ) $.
    $( ` _J0 ` is strictly monotonic over its second argument when its first
       argument is zero.  (Contributed by BTernaryTau, 19-Sep-2026.) $)
    j00smo $p |- Smo F $=
      ( vy vz con0 c0 cv cop ccj0 cfv wcel 0elon cr0 cep mpan wa wbr wceq fvex
      co df-ov cxp wiso wf1o j0iso isof1o f1of mp2b fovcl eqeltrrid fmpti ordon
      wf cun 0un eleq12i clexo wo orc a1i simpl simpr brr0d imbitrrid biimtrrid
      wb opelxpi isorel syl2an epeli opeq2 fveq2d fvmpt breqan12d bitr4d sylibd
      bitr3id fdmi issmo ) DEBFAFFGAHZIZJKZBCWAFLZWCGWAJUAZFGWAJUBGFLZWDWEFLMGW
      AFFFJFFUCZFNOJUDZWGFJUEWGFJUNUFWGFNOJUGWGFJUHUIUJPUKULZUMDHZFLZEHZFLZQZWJ
      WLLZGWJIZGWLIZNRZWJBKZWLBKZLZWOGWJUOZGWLUOZLZWNWRXBWJXCWLWJUPWLUPUQXDWRWN
      XDXBXCSWPWQURRQZUSXDXEUTWNGWJGWLWFWNMVAZWKWMVBXFWKWMVCVDVEVFWNWRWPJKZWQJK
      ZORZXAWKWPWGLZWQWGLZWRXIVGZWMWFWKXJMGWJFFVHPWFWMXKMGWLFFVHPWHXJXKQXLUFWGF
      WPWQNOJVIPVJXAWSWTORWNXIWSWTWLBTVKWKWMWSXGWTXHOAWJWCXGFBWAWJSWBWPJWAWJGVL
      VMCWPJTVNAWLWCXHFBWAWLSWBWQJWAWLGVLVMCWQJTVNVOVRVPVQFFBWIVSVT $.
  $}

  ${
    $d A x $.  $d B x $.
    $( The value of ` _J0 ` is at least the maximum of its two arguments.
       Proposition 15.1(1) of [TakeutiZaring] p. 154.  (Contributed by
       BTernaryTau, 22-Sep-2026.) $)
    maxssj0 $p |- ( ( A e. On /\ B e. On ) ->
        ( A u. B ) C_ ( _J0 ` <. A , B >. ) ) $=
      ( vx con0 wcel wa c0 cun cop cr0 wbr ccj0 cfv wss wceq cep wb fvex syl wn
      j0on cxp 0elon onun2 opelxpd opelxpi wiso j0iso isorel mpan syl2anc epeli
      a1i bitrdi cv cmpt wfn wsmo eqid fnmpti j00smo smogt mp3an12 opeq2 fveq2d
      fvmpt sseqtrd wi ontr2 sylancl mpand sylbid onelss mpsylsyld eqcom biimpi
      uneq1 0un eqtrdi opeq12d sseq2d syl5ibcom wo clexo simpl simpr brr0d word
      eloni ordirr 3syl eleq1i sylnibr orel1 olc impbid1 bitrd mpbirand brlexod
      intnand adantl onunel 3anidm23 mtbird orel2 orc 3bitrd wne on0eln0 adantr
      df-ne xor3 nbior sylbir mpjaod ) ADEZBDEZFZGABHZIZABIZJKZXSYALMZNZAGOZYCD
      EZXRYBXSYCEZYDYAUAZXRYBXTLMZYCEZYGXRYBYIYCPKZYJXRXTDDUBZEZYAYLEZYBYKQZXRG
      XSDDGDEXRUCUMZABUDZUEABDDUFYLDJPLUGYMYNFYOUHYLDXTYAJPLUIUJUKYIYCYALRULUNX
      RXSYINZYJYGXRXSDEZYRYQYSXSXSCDGCUOZIZLMZUPZMZYIUUCDUQUUCURYSXSUUDNCDUUBUU
      CUUALRUUCUSZUTCUUCUUEVADXSUUCVBVCCXSUUBYIDUUCYTXSOUUAXTLYTXSGVDVEUUEXTLRV
      FVGSZXRYSYFYRYJFYGVHYQYHXSYIYCVIVJVKVLYCXSVMVNXRYRYEYDUUFYEYIYCXSYEXTYALY
      EGAXSBYEGAOZAGVOVPYEXSGBHBAGBVQBVRVSVTVEWAWBXRYBYETZQZYBYEWCZXRYBGAEZUUHX
      RYBXTYAWDKZUUKUUGXSBEZFZWCZUUKXRYBGXSHZXSOZUULUUQXRXSVRZUMXRYBUUPXSEZUUQU
      ULFZWCZUUTXRGXSABYPYQXPXQWEZXPXQWFZWGXRUUSTZUVAUUTQXRXSXSEZUUSXRYSXSWHUVE
      TYQXSWIXSWJWKUUPXSXSUURWLWMUVDUVAUUTUUSUUTWNUUTUUSWOWPSWQWRXRGXSABYPYQUVB
      UVCWSXRUUNTZUUOUUKQXRUUMUUGXRUUMABEZBBEZFZXQUVITXPXQUVHUVGXQBWHUVHTBWIBWJ
      SWTXAXPXQUUMUVIQABBXBXCXDWTUVFUUOUUKUUNUUKXEUUKUUNXFWPSXGXRUUKAGXHZUUHXPU
      UKUVJQXQAXIXJAGXKUNWQUUIYBYEQTUUJYBYEXLYBYEXMXNSXO $.
  $}

  ${
    $d A x y $.  $d B x y $.
    $( Lemma for ~ j0ltaleph .  (Contributed by BTernaryTau, 25-Sep-2026.) $)
    j0ltalephlem $p |- ( ( A e. On /\ B e. On ) ->
        ( _J0 ` <. A , B >. ) ~<_ ( suc ( A u. B ) X. suc ( A u. B ) ) ) $=
      ( vx vy con0 wcel wa cop ccj0 cr0 ccnv csn wbr cvv cep cin wss wb syl2anc
      cima cfv cen cun csuc cxp cdom cres wf1o fvex wiso j0iso opelxpi wceq crn
      imassrn dfdm4 dmr0ss eqsstrri sstri sseqin2 mpbi eqcomi epini ineq2i j0on
      cdm onssi eqtr2i isoini2 sylancr isof1o f1ocnv 3syl onun2 onsuc syl xpexd
      f1oeng cv wral simplrl simplrr simplll simpllr opex eliniseg ax-mp bilani
      wi r0maxss unssad onsssuc mpbid unssbd ex ralrimivva ssrel2 sylibr ssdomg
      opelxpd sylc endomtr ) AEFZBEFZGZABHZIUAZJKZXFLZTZUBMZXJABUCZUDZXMUEZUFMZ
      XGXNUFMXEXGNFXGXJIXJUGZKZUHZXKXFIUIZXEXJXGJOXPUJZXJXGXPUHXRXEEEUEZEJOIUJX
      FYAFXTUKABEEULYAEXJXGJOIXFYAXJPZXJXJYAQZYBXJUMXJXHUNZYAXHXIUOYDJVFYAJUPUQ
      URUSZXJYAUTVAVBEOKXGLTZPEXGPZXGYFXGEXGXSVCVDXGEQYGXGUMXGXFVEVGXGEUTVAVHVI
      VJXJXGJOXPVKXJXGXPVLVMXGXJNXQVRVJXEXNNFXJXNQZXOXEXMXMEEXEXLEFZXMEFABVNZXL
      VOVPZYKVQXECVSZDVSZHZXJFZYNXNFZWIZDEVTCEVTZYHXEYQCDEEXEYLEFZYMEFZGZGZYOYP
      UUBYOGZYLYMXMXMUUCYLXLQZYLXMFZUUCYLYMXLUUCYLYMABXEYSYTYOWAZXEYSYTYOWBZXCX
      DUUAYOWCZXCXDUUAYOWDZYOYNXFJMZUUBXFNFYOUUJRABWEJXFYNNYLYMWEWFWGWHWJZWKUUC
      YSYIUUDUUERUUFUUCXCXDYIUUHUUIYJSZYLXLWLSWMUUCYMXLQZYMXMFZUUCYLYMXLUUKWNUU
      CYTYIUUMUUNRUUGUULYMXLWLSWMWTWOWPYCYHYRRYECDEEXJXNWQWGWRXJXNNWSXAXGXJXNXB
      S $.
  $}

  $( The value of ` _J0 ` is less than an aleph if its two arguments are less
     than that aleph.  Proposition 15.1(2) of [TakeutiZaring] p. 154.
     (Contributed by BTernaryTau, 25-Sep-2026.) $)
  j0ltaleph $p |- ( ( A e. ( aleph ` C ) /\ B e. ( aleph ` C ) ) ->
      ( _J0 ` <. A , B >. ) e. ( aleph ` C ) ) $=
    ( con0 wcel cale cfv wa wi com cdom wbr wn csdm omelon mp2an oneli cfn syl
    wb cop ccj0 w3a wo j0on domtriord con2bii sdomel sylbir cun alephon anim12i
    orri csuc 3adant3 cxp j0ltalephlem xpfi anidms domfi expcom ccrd cdm onenon
    sylan infinfnum mp2b biimpri nsyli onun2 onsuc 3syl sylibd cen infxpidm2 ex
    domentr syl6an onunel mp3an3 syl2an ibir wlim alephislim limsuc sylbi mpbid
    3ad2ant3 alephsdom stoic3 jctird domsdomtr syl6 syld mpan sylibrd alephgeom
    wss biimpi sselda 3ad2antl3 jaod mpi 3expia com12 c0 alephfnon fndmi eleq2i
    wceq ndmfv sylnbir nel02 intnanrd pm2.21d pm2.61i ) CDEZACFGZEZBXREZHZABUAZ
    UBGZXREZIYAXQYDXSXTXQYDXSXTXQUCZJYCKLZYCJEZUDYDYFYGYFMYCJNLZYGYFYHJDEZYCDEZ
    YFYHMTOYBUEZJYCUFPUGYJYIYHYGIYKOYCJUHPUIUMYEYFYDYGYEYFYCXRNLZYDYEYFJABUJZUN
    ZKLZYLYEADEZBDEZHZYFYOIXSXTYRXQXSYPXTYQXRACUKZQZXRBYSQZULZUOZYRYFYNREZMZYOY
    RUUDYCREZYFYRYCYNYNUPZKLZUUDUUFIABUQZUUDUUHUUFUUDUUGREZUUHUUFUUDUUJYNYNURUS
    UUGYCUTVEVASUUFMZYFYJYCVBVCZEUUKYFTYKYCVDYCVFVGVHVIYRYNUULEZUUEYOTYRYMDEZYN
    DEZUUMABVJZYMVKZYNVDVLZYNVFSVMSYEYOYCYNKLZYNXRNLZHYLYEYOUUSUUTYEYRYOUUSIUUC
    YRUUHYOUUGYNVNLZUUSUUIYRYOUVAYRUUMYOUVAUURYNVOVEVPYCUUGYNVQVRSYEYNXREZUUTYE
    YMXREZUVBXSXTUVCXQYAUVCXSYPYQUVCYATZXTYTUUAYPYQXRDEUVDYSABXRVSVTWAWBUOXQXSU
    VCUVBTZXTXQXRWCUVECWDXRYMWEWFWHWGXSXTUUOXQUVBUUTTYAYRUUNUUOUUBUUPUUQVLYNCWI
    WJWGWKYCYNXRWLWMWNXQXSYDYLTZXTYJXQUVFYKYCCWIWOWHWPYEYGYDXQXSYGYDXTXQJXRYCXQ
    JXRWRCWQWSWTXAVPXBXCXDXEXQMZYAYDUVGXSXTUVGXRXFXJZXSMXQCFVCZEUVHUVIDCDFXGXHX
    ICFXKXLXRAXMSXNXOXP $.

  ${
    $d n x y z $.
    $( Alternate definition of ` _J ` as a one-argument function.  (Contributed
       by BTernaryTau, 4-Oct-2026.) $)
    dfj2 $p |- _J = ( x e. ( ( On X. On ) X. 9o ) |->
        ( ( 9o .o ( _J0 ` ( 1st ` x ) ) ) +o ( 2nd ` x ) ) ) $=
      ( vy vz vn cj con0 c9o cv cop ccj0 cfv comu coa cmpt3 cxp c1st c2nd sylbi
      co wceq cmpt df-j cotp df-ot eqeq2i opex vex op1std fveq2d oveq2d oveq12d
      op2ndd mpt3mpt eqtr4i ) EBCDFFGGBHZCHZIZJKZLSZDHZMSZNAFFOGOGAHZPKZJKZLSZV
      BQKZMSZUABCDUBBCDAFFGVGVAVBUOUPUTUCZTZVEUSVFUTMVIVDURGLVIVCUQJVIVBUQUTIZT
      ZVCUQTVHVJVBUOUPUTUDUEZUQUTVBUOUPUFZDUGZUHRUIUJVIVKVFUTTVLUQUTVBVMVNULRUK
      UMUN $.
  $}

  ${
    $d ph n x y $.  $d A n x y $.  $d N n x y $.
    jval2.1 $e |- ( ph -> A e. ( On X. On ) ) $.
    jval2.2 $e |- ( ph -> N e. 9o ) $.
    $( The value of ` _J ` at an ordered pair.  See ~ jval for a version where
       the argument is an ordered triple.  (Contributed by BTernaryTau,
       24-Nov-2026.) $)
    jval2 $p |- ( ph -> ( _J ` <. A , N >. ) = ( ( 9o .o ( _J0 ` A ) ) +o N ) )
        $=
      ( vx vy vn con0 c9o cv cop ccj0 cfv comu co coa cj cvv wceq opelxpd ovexd
      cxp cotp df-ot eqeq2i vex opth2 simplbi fveq2 oveq2d oveq1d syl simplbiim
      opex oveq2 eqtrd sylbi adantl df-j mpt3fvd ) AFGHIIJJFKZGKZLZMNZOPZHKZQPZ
      RSBCLZJBMNZOPZCQPZABCIIUCJDEUAAVKCQUBVIVBVCVGUDZTZVLVHTZAVNVIVDVGLZTZVOVM
      VPVIVBVCVGUEUFVQVLVFCQPZVHVQBVDTZVLVRTVQVSCVGTZBCVDVGVBVCUOHUGUHZUIVSVKVF
      CQVSVJVEJOBVDMUJUKULUMVQVSVTVRVHTWACVGVFQUPUNUQURUSFGHUTVA $.
  $}

  ${
    jval.1 $e |- ( ph -> A e. On ) $.
    jval.2 $e |- ( ph -> B e. On ) $.
    jval.3 $e |- ( ph -> N e. 9o ) $.
    $( The value of ` _J ` at an ordered triple.  See ~ jval2 for a version
       where the argument is an ordered pair.  (Contributed by BTernaryTau,
       24-Nov-2026.) $)
    jval $p |- ( ph -> ( _J ` <. A , B , N >. ) =
        ( ( 9o .o ( _J0 ` <. A , B >. ) ) +o N ) ) $=
      ( cotp cj cfv cop c9o ccj0 comu co coa df-ot fveq2i con0 opelxpd eqtrid
      jval2 ) ABCDHZIJBCKZDKZIJLUDMJNODPOUCUEIBCDQRAUDDABCSSEFTGUBUA $.
  $}

  ${
    $d w z $.  $d n w x y $.
    $( ` _J ` is a one-to-one function.  Part of Proposition 15.3 of
       [TakeutiZaring] p. 155.  (Contributed by BTernaryTau, 6-Oct-2026.) $)
    jf1 $p |- _J : ( ( On X. On ) X. 9o ) -1-1-> On $=
      ( vw vz con0 cxp c9o cj c1st cfv ccj0 comu co c2nd coa wcel wral wceq 9on
      wi wa a1i wf1 cv j0on omcl mp2an xp2nd onelon sylancr oacl w3a c0 wne c8o
      rgen csuc df-9o nsuceq0 eqnetri 3ad2ant1 3ad2ant2 simp3 omeueq xp1st wf1o
      cr0 cep wiso j0iso isof1o ax-mp f1of1 f1veqaeq mpan syl2an anim1d 3adant3
      mpd wb xpopth mpbid 3expia rgen2 dfj2 2fveq3 fveq2 oveq12d f1mpt mpbir2an
      oveq2d ) CCDZEDZCFUAEAUBZGHZIHZJKZWLLHZMKZCNZAWKOWQEBUBZGHZIHZJKZWSLHZMKZ
      PZWLWSPZRZBWKOAWKOWRAWKWLWKNZWOCNZWPCNZWRECNZWNCNZXIQWMUCZEWNUDUEXHXKWPEN
      ZXJQWLWJEUFZEWPUGUHWOWPUIUHUNXGABWKWKXHWSWKNZXEXFXHXPXEUJZWMWTPZWPXCPZSZX
      FXQWNXAPZXSSZXTXQEWNWPXAXCXKXQQTEUKULXQEUMUOUKUPUMUQURTXLXQXMTXHXPXNXEXOU
      SXACNXQWTUCTXPXHXCENXEWSWJEUFUTXHXPXEVAVBXHXPYBXTRXEXHXPSYAXRXSXHWMWJNZWT
      WJNZYAXRRZXPWLWJEVCWSWJEVCWJCIUAZYCYDSYEWJCIVDZYFWJCVEVFIVGYGVHWJCVEVFIVI
      VJWJCIVKVJWJCWMWTIVLVMVNVOVPVQXHXPXTXFVRXEWLWSWJEWJEVSVPVTWAWBABWKCWQXDFA
      WCXFWOXBWPXCMXFWNXAEJWLWSIGWDWIWLWSLWEWFWGWH $.
  $}

  ${
    $d u v w z $.  $d t u v w $.  $d n x y z $.
    $( ` _J ` is a bijection from ` ( ( On X. On ) X. 9o ) ` to ` On ` .
       Proposition 15.3 of [TakeutiZaring] p. 155.  (Contributed by
       BTernaryTau, 6-Oct-2026.) $)
    jf1o $p |- _J : ( ( On X. On ) X. 9o ) -1-1-onto-> On $=
      ( vw vz vu vv vt con0 cxp c9o cj wf1o wceq jf1 cv cfv ccj0 comu wrex wcel
      co coa wf1 crn wf wss f1f frn mp2b c1st c2nd cab wi ssab wne 9on c8o csuc
      c0 df-9o nsuceq0 eqnetri omeulem1 mp3an13 wfo cr0 wiso j0iso isof1o f1ofo
      cep foelcdmi mpan oveq2 oveq1d eqeq2d eqcom bitrdi rexbidv biimprcd mpan9
      reximdv rexlimiva syl cop op1std fveq2d oveq2d op2ndd rexxp sylibr mpgbir
      vex oveq12d dfj2 rnmpt sseqtrri eqssi dff1o5 mpbir2an ) FFGZHGZFIJWTFIUAZ
      IUBZFKLXBFXAWTFIUCXBFUDLWTFIUEWTFIUFUGFAMZHBMZUHNZONZPSZXDUINZTSZKZBWTQZA
      UJZXBFXLUDXCFRZXKUKAXKAFULXMXCHCMZONZPSZDMZTSZKZDHQZCWSQZXKXMHEMZPSZXQTSZ
      XCKZDHQZEFQZYAHFRXMHUQUMYGUNHUOUPUQURUOUSUTEDHXCVAVBYFYAEFYBFRZXOYBKZCWSQ
      ZYFYAWSFOVCZYHYJWSFVDVIOVEWSFOJYKVFWSFVDVIOVGWSFOVHUGCWSFOYBVJVKYFYIXTCWS
      YIXTYFYIXSYEDHYIXSXCYDKYEYIXRYDXCYIXPYCXQTXOYBHPVLVMVNXCYDVOVPVQVRVTVSWAW
      BXJXSBCDWSHXDXNXQWCKZXIXRXCYLXGXPXHXQTYLXFXOHPYLXEXNOXNXQXDCWKZDWKZWDWEWF
      XNXQXDYMYNWGWLVNWHWIWJBAWTXIIBWMWNWOWPWTFIWQWR $.
  $}

  $( Function values of ` _J ` are ordinals.  (Contributed by BTernaryTau,
     25-Nov-2026.) $)
  jon $p |- ( _J ` A ) e. On $=
    ( con0 cxp c9o cj jf1 f1imfi 0elon f0cli ) BBCDCZBAEJBEFGHI $.

  ${
    maxssj.1 $e |- ( ph -> A e. On ) $.
    maxssj.2 $e |- ( ph -> B e. On ) $.
    maxssj.3 $e |- ( ph -> N e. 9o ) $.
    $( The value of ` _J ` is at least the maximum of its first two arguments.
       (Contributed by BTernaryTau, 25-Nov-2026.) $)
    maxssj $p |- ( ph -> ( A u. B ) C_ ( _J ` <. A , B , N >. ) ) $=
      ( cun c9o cop ccj0 cfv comu co con0 wcel wss 9on mp2an sylancr cj maxssj0
      coa cotp syl2anc j0on wa c0 0lt9o omword2 mpan2 omcl onelon oaword1 sstrd
      sstrid jval sseqtrrd ) ABCHZIBCJZKLZMNZDUCNZBCDUDUALAUSVAVCABOPCOPUSVAQEF
      BCUBUEAVAVBVCVAOPZIOPZVAVBQZUTUFZRVDVEUGUHIPVFUIVAIUJUKSAVBOPZDOPZVBVCQVE
      VDVHRVGIVAULSAVEDIPVIRGIDUMTVBDUNTUPUOABCDEFGUQUR $.
  $}

  ${
    $d n x y z $.
    $( Alternate definition of ` _K1 ` using maps-to notation.  (Contributed by
       BTernaryTau, 9-Oct-2026.) $)
    dfk12 $p |- _K1 = ( x e. On |-> ( 1st ` ( 1st ` ( `' _J ` x ) ) ) ) $=
      ( vz vy vn cv con0 wcel cotp cj cfv wceq wrex c9o wa copab wi w3a cvv vex
      adantr ccnv c1st ck1 cmpt simpl simpllr simpr simplr simplll eqcom cxp wb
      otelxp wf1o jf1o f1ocnvfvb mp3an1 sylanbr c2nd 3pm3.2i oteqimp mpi simp1d
      eqcomd biimtrdi biimtrid syl31anc rexlimdva impr f1ocnvdm mpan xp1st 3syl
      jca eleq1 adantl mpbird oteq3 eqeq2d oteq2 syl ot1st2nd eqtr4d 2rspcedvdw
      xp2nd oteq1 biimprd imbitrrdi reximdva syldan mpd mpbiri rexlimivw impbii
      jon jccil opabbii df-k1 pm4.71ri eqtri df-mpt 3eqtr4i ) AEZFGZBEZFGZXCXEC
      EZDEZHZIJZKZCFLZDMLZNZNZABOZXDXEXCIUAJZUBJZUBJZKZNZABOUCAFXSUDXOYAABXOYAX
      OXDXTXDXNUEXDXFXMXTXDXFNZXLXTDMYBXHMGZNZXKXTCFYDXGFGZNZXFYEYCXDXKXTPXDXFY
      CYEUFZYDYEUGZYBYCYEUHZXDXFYCYEUIZXKXJXCKZXFYEYCQZXDNZXTXCXJUJZYMYKXQXIKZX
      TYLXIFFUKZMUKZGZXDYKYOULZXEXGXHFFMUMYQFIUNZYRXDYSUOYQFXIXCIUPUQURZYOXSXEY
      OXSXEKZXRUSJZXGKZXQUSJZXHKZYOXERGZXGRGZXHRGZQUUBUUDUUFQUUGUUHUUIBSCSDSUTX
      EXGXHXQRRRVAVBVCVDVEVFVGVHVHVIVNYAXNXDYAXFXMYAXFXSFGZXDUUJXTXDXQYQGZXRYPG
      ZUUJYTXDUUKUOYQFXCIVJVKZXQYPMVLZXRFFVLVMTXTXFUUJULXDXEXSFVOVPVQZYAYOCFLZD
      MLZXMYAYOXQXEXGUUEHZKXQXEUUCUUEHZKDCUUEUUCMFXHUUEKXIUURXQXHUUEXEXGVRVSXGU
      UCKUURUUSXQXGUUCXEUUEVTVSXDUUEMGZXTXDUUKUUTUUMXQYPMWEWATXDUUCFGZXTXDUUKUU
      LUVAUUMUUNXRFFWEVMTYAXQXSUUCUUEHZUUSXDXQUVBKZXTXDUUKUVCUUMXQFFMWBWATXTUUS
      UVBKXDXEXSUUCUUEWFVPWCWDXDXTXFUUQXMPUUOYBUUPXLDMYDYOXKCFYFXFYEYCXDYOXKPYG
      YHYIYJYMYOYKXKYMYKYOUUAWGYNWHVGWIWIWJWKVNXMXDXFXLXDDMXKXDCFXKXDXJFGXIWOXC
      XJFVOWLWMWMVPZWPWNWQUCXNABOXPBCADWRXNXOABXNXDUVDWSWQWTABFXSXAXB $.
  $}

  ${
    $d n x y z $.
    $( Alternate definition of ` _K2 ` using maps-to notation.  (Contributed by
       BTernaryTau, 10-Oct-2026.) $)
    dfk22 $p |- _K2 = ( x e. On |-> ( 2nd ` ( 1st ` ( `' _J ` x ) ) ) ) $=
      ( vy vz vn cv con0 wcel cotp cj cfv wceq wrex c9o wa copab wi w3a cvv vex
      adantr ccnv c1st c2nd ck2 simpl simpr simpllr simplr simplll eqcom cxp wb
      cmpt otelxp wf1o jf1o f1ocnvfvb mp3an1 sylanbr 3pm3.2i oteqimp mpi simp2d
      eqcomd biimtrdi biimtrid syl31anc rexlimdva impr jca f1ocnvdm xp1st xp2nd
      mpan eleq1 adantl mpbird oteq3 eqeq2d oteq1 syl ot1st2nd oteq2 2rspcedvdw
      3syl eqtr4d biimprd imbitrrdi reximdva syldan mpd mpbiri rexlimivw impbii
      jon jccil opabbii df-k2 pm4.71ri eqtri df-mpt 3eqtr4i ) AEZFGZBEZFGZXCCEZ
      XEDEZHZIJZKZCFLZDMLZNZNZABOZXDXEXCIUAJZUBJZUCJZKZNZABOUDAFXSUMXOYAABXOYAX
      OXDXTXDXNUEXDXFXMXTXDXFNZXLXTDMYBXHMGZNZXKXTCFYDXGFGZNZYEXFYCXDXKXTPYDYEU
      FZXDXFYCYEUGZYBYCYEUHZXDXFYCYEUIZXKXJXCKZYEXFYCQZXDNZXTXCXJUJZYMYKXQXIKZX
      TYLXIFFUKZMUKZGZXDYKYOULZXGXEXHFFMUNYQFIUOZYRXDYSUPYQFXIXCIUQURUSZYOXSXEY
      OXRUBJZXGKZXSXEKZXQUCJZXHKZYOXGRGZXERGZXHRGZQUUCUUDUUFQUUGUUHUUICSBSDSUTX
      GXEXHXQRRRVAVBVCVDVEVFVGVHVHVIVJYAXNXDYAXFXMYAXFXSFGZXDUUJXTXDXQYQGZXRYPG
      ZUUJYTXDUUKUPYQFXCIVKVNZXQYPMVLZXRFFVMWETXTXFUUJULXDXEXSFVOVPVQZYAYOCFLZD
      MLZXMYAYOXQXGXEUUEHZKXQUUBXEUUEHZKDCUUEUUBMFXHUUEKXIUURXQXHUUEXGXEVRVSXGU
      UBKUURUUSXQXGUUBXEUUEVTVSXDUUEMGZXTXDUUKUUTUUMXQYPMVMWATXDUUBFGZXTXDUUKUU
      LUVAUUMUUNXRFFVLWETYAXQUUBXSUUEHZUUSXDXQUVBKZXTXDUUKUVCUUMXQFFMWBWATXTUUS
      UVBKXDXEXSUUBUUEWCVPWFWDXDXTXFUUQXMPUUOYBUUPXLDMYDYOXKCFYFYEXFYCXDYOXKPYG
      YHYIYJYMYOYKXKYMYKYOUUAWGYNWHVGWIWIWJWKVJXMXDXFXLXDDMXKXDCFXKXDXJFGXIWOXC
      XJFVOWLWMWMVPZWPWNWQUDXNABOXPCBADWRXNXOABXNXDUVDWSWQWTABFXSXAXB $.
  $}

  ${
    $d n x y z $.
    $( Alternate definition of ` _K3 ` using maps-to notation.  (Contributed by
       BTernaryTau, 10-Oct-2026.) $)
    dfk32 $p |- _K3 = ( x e. On |-> ( 2nd ` ( `' _J ` x ) ) ) $=
      ( vn vz vy cv con0 wcel c9o cotp cj cfv wceq wrex wa copab wi w3a cvv vex
      adantr ccnv c2nd ck3 cmpt simpl simplr simpr simpllr simplll eqcom cxp wb
      otelxp wf1o jf1o f1ocnvfvb mp3an1 sylanbr c1st 3pm3.2i oteqimp mpi simp3d
      eqcomd biimtrdi biimtrid syl31anc rexlimdva impr jca f1ocnvdm xp2nd eleq1
      mpan syl adantl mpbird oteq1 eqeq2d oteq2 xp1st ot1st2nd oteq3 2rspcedvdw
      3syl eqtr4d biimprd imbitrrdi reximdva syldan mpd mpbiri rexlimivw impbii
      jon jccil opabbii df-k3 pm4.71ri eqtri df-mpt 3eqtr4i ) AEZFGZBEZHGZXCCEZ
      DEZXEIZJKZLZDFMZCFMZNZNZABOZXDXEXCJUAKZUBKZLZNZABOUCAFXRUDXOXTABXOXTXOXDX
      SXDXNUEXDXFXMXSXDXFNZXLXSCFYAXGFGZNZXKXSDFYCXHFGZNZYBYDXFXDXKXSPYAYBYDUFZ
      YCYDUGZXDXFYBYDUHZXDXFYBYDUIZXKXJXCLZYBYDXFQZXDNZXSXCXJUJZYLYJXQXILZXSYKX
      IFFUKZHUKZGZXDYJYNULZXGXHXEFFHUMYPFJUNZYQXDYRUOYPFXIXCJUPUQURZYNXRXEYNXQU
      SKZUSKZXGLZUUAUBKZXHLZXRXELZYNXGRGZXHRGZXERGZQUUCUUEUUFQUUGUUHUUICSDSBSUT
      XGXHXEXQRRRVAVBVCVDVEVFVGVHVHVIVJXTXNXDXTXFXMXTXFXRHGZXDUUJXSXDXQYPGZUUJY
      SXDUUKUOYPFXCJVKVNZXQYOHVLVOTXSXFUUJULXDXEXRHVMVPVQZXTYNDFMZCFMZXMXTYNXQU
      UBXHXEIZLXQUUBUUDXEIZLCDUUBUUDFFXGUUBLXIUUPXQXGUUBXHXEVRVSXHUUDLUUPUUQXQX
      HUUDUUBXEVTVSXDUUBFGZXSXDUUKUUAYOGZUURUULXQYOHWAZUUAFFWAWETXDUUDFGZXSXDUU
      KUUSUVAUULUUTUUAFFVLWETXTXQUUBUUDXRIZUUQXDXQUVBLZXSXDUUKUVCUULXQFFHWBVOTX
      SUUQUVBLXDXEXRUUBUUDWCVPWFWDXDXSXFUUOXMPUUMYAUUNXLCFYCYNXKDFYEYBYDXFXDYNX
      KPYFYGYHYIYLYNYJXKYLYJYNYTWGYMWHVGWIWIWJWKVJXMXDXFXLXDCFXKXDDFXKXDXJFGXIW
      OXCXJFVMWLWMWMVPZWPWNWQUCXNABOXPCDABWRXNXOABXNXDUVDWSWQWTABFXRXAXB $.
  $}

  ${
    $d A x $.
    $( Values of the ` _K1 ` function are ordinals.  (Contributed by
       BTernaryTau, 11-Oct-2026.) $)
    k1on $p |- ( _K1 ` A ) e. On $=
      ( vx con0 wcel ck1 cfv cj ccnv c1st cv wceq 2fveq3 fveq2d dfk12 fvmpt cxp
      fvex c9o wf1o xp1st jf1o f1ocnvdm mpan eqeltrd wn fvmptndm 0elon eqeltrdi
      3syl c0 pm2.61i ) ACDZAEFZCDULUMAGHZFZIFZIFZCBABJZUNFIFZIFZUQCEURAKUSUPIU
      RAIUNLMBNZUPIQOULUOCCPZRPZDZUPVBDUQCDVCCGSULVDUAVCCAGUBUCUOVBRTUPCCTUIUDU
      LUEUMUJCBCUTEAVAUFUGUHUK $.
  $}

  ${
    $d A x $.
    $( Values of the ` _K2 ` function are ordinals.  (Contributed by
       BTernaryTau, 11-Oct-2026.) $)
    k2on $p |- ( _K2 ` A ) e. On $=
      ( vx con0 wcel ck2 cfv cj ccnv c1st c2nd cv wceq 2fveq3 fveq2d dfk22 fvex
      fvmpt cxp c9o wf1o jf1o f1ocnvdm xp1st xp2nd eqeltrd wn c0 fvmptndm 0elon
      mpan 3syl eqeltrdi pm2.61i ) ACDZAEFZCDUNUOAGHZFZIFZJFZCBABKZUPFIFZJFZUSC
      EUTALVAURJUTAIUPMNBOZURJPQUNUQCCRZSRZDZURVDDUSCDVECGTUNVFUAVECAGUBUJUQVDS
      UCURCCUDUKUEUNUFUOUGCBCVBEAVCUHUIULUM $.
  $}

  ${
    $d A x $.
    $( Values of the ` _K3 ` function are ordinals less than 9.  (Contributed
       by BTernaryTau, 11-Oct-2026.) $)
    k39o $p |- ( _K3 ` A ) e. 9o $=
      ( vx con0 wcel ck3 cfv c9o cj ccnv c2nd 2fveq3 dfk32 fvex fvmpt wf1o jf1o
      cv cxp c0 c8o f1ocnvdm mpan xp2nd syl eqeltrd fvmptndm csuc df-9o nsuceq0
      wn wne eqnetri wb 9on on0eln0 ax-mp mpbir eqeltrdi pm2.61i ) ACDZAEFZGDUT
      VAAHIZFZJFZGBABQZVBFJFZVDCEVEAJVBKBLZVCJMNUTVCCCRZGRZDZVDGDVICHOUTVJPVICA
      HUAUBVCVHGUCUDUEUTUJVASGBCVFEAVGUFSGDZGSUKZGTUGSUHTUIULGCDVKVLUMUNGUOUPUQ
      URUS $.
  $}

  ${
    $d A x $.
    $( Identity law for the ` _J ` function.  Proposition 15.8 of
       [TakeutiZaring] p. 156.  (Contributed by BTernaryTau, 11-Oct-2026.) $)
    jk1k2k3 $p |- ( A e. On ->
        A = ( _J ` <. ( _K1 ` A ) , ( _K2 ` A ) , ( _K3 ` A ) >. ) ) $=
      ( vx con0 wcel ck1 cfv ck2 ck3 cj wceq cxp c9o c1st c2nd jf1o 2fveq3 fvex
      fveq2d fvmpt eqcomd cotp ccnv w3a wa wf1o f1ocnvdm mpan dfk12 dfk22 dfk32
      cv 3jca jca k1on k2on k39o el2xptp0 mp3an sylib eqeltrrd f1ocnvfvb mp3an1
      wb mpancom mpbird ) ACDZAEFZAGFZAHFZUAZIFZAVFVKAJZAIUBZFZVJJZVFVNCCKLKZDZ
      VNMFZMFZVGJZVRNFZVHJZVNNFZVIJZUCZUDZVOVFVQWEVPCIUEZVFVQOVPCAIUFUGZVFVTWBW
      DVFVGVSBABUKZVMFZMFZMFVSCEWIAJZWKVRMWIAMVMPZRBUHVRMQSTVFVHWABAWKNFWACGWLW
      KVRNWMRBUIVRNQSTVFVIWCBAWJNFWCCHWIANVMPBUJVNNQSTULUMVGCDVHCDVILDWFVOVCAUN
      AUOAUPVNCCLVGVHVIUQURUSZVJVPDZVFVLVOVCZVFVNVJVPWNWHUTWGWOVFWPOVPCVJAIVAVB
      VDVET $.
  $}

  ${
    kj.1 $e |- ( ph -> A e. On ) $.
    kj.2 $e |- ( ph -> B e. On ) $.
    kj.3 $e |- ( ph -> N e. 9o ) $.
    $( Identity laws for the ` _K1 ` , ` _K2 ` , and ` _K3 ` functions.
       Corollary 15.9 of [TakeutiZaring] p. 156.  (Contributed by BTernaryTau,
       23-Nov-2026.) $)
    k1k2k3j $p |- ( ph -> ( ( _K1 ` ( _J ` <. A , B , N >. ) ) = A /\
        ( _K2 ` ( _J ` <. A , B , N >. ) ) = B /\
        ( _K3 ` ( _J ` <. A , B , N >. ) ) = N ) ) $=
      ( cotp cj cfv ck1 ck2 ck3 wceq con0 cxp c9o wcel otelxp fvex w3a mpbir3an
      syl3anbrc k1on k2on k39o wf1 wa jf1 jon jk1k2k3 f1veqaeq mpi mpan sylancl
      ax-mp eqcomd otth sylib ) ABCDHZIJZKJZVALJZVAMJZHZUTNVBBNVCCNVDDNUAAUTVEA
      UTOOPQPZRZVEVFRZUTVENZABORCORDQRVGEFGBCDOOQSUCVHVBORVCORVDQRVAUDVAUEVAUFV
      BVCVDOOQSUBVFOIUGZVGVHUHZVIUIVJVKUHVAVEIJNZVIVAORVLUTUJVAUKUPVFOUTVEIULUM
      UNUOUQVBVCBCVDDVAKTVALTVAMTURUS $.
  $}

  ${
    k1j.1 $e |- ( ph -> A e. On ) $.
    k1j.2 $e |- ( ph -> B e. On ) $.
    k1j.3 $e |- ( ph -> N e. 9o ) $.
    $( Identity law for the ` _K1 ` function.  Corollary 15.9(1) of
       [TakeutiZaring] p. 156.  (Contributed by BTernaryTau, 25-Nov-2026.) $)
    k1j $p |- ( ph -> ( _K1 ` ( _J ` <. A , B , N >. ) ) = A ) $=
      ( cotp cj cfv ck1 wceq ck2 ck3 k1k2k3j simp1d ) ABCDHIJZKJBLQMJCLQNJDLABC
      DEFGOP $.
  $}

  ${
    k2j.1 $e |- ( ph -> A e. On ) $.
    k2j.2 $e |- ( ph -> B e. On ) $.
    k2j.3 $e |- ( ph -> N e. 9o ) $.
    $( Identity law for the ` _K2 ` function.  Corollary 15.9(2) of
       [TakeutiZaring] p. 156.  (Contributed by BTernaryTau, 25-Nov-2026.) $)
    k2j $p |- ( ph -> ( _K2 ` ( _J ` <. A , B , N >. ) ) = B ) $=
      ( cotp cj cfv ck1 wceq ck2 ck3 k1k2k3j simp2d ) ABCDHIJZKJBLQMJCLQNJDLABC
      DEFGOP $.
  $}

  ${
    k3j.1 $e |- ( ph -> A e. On ) $.
    k3j.2 $e |- ( ph -> B e. On ) $.
    k3j.3 $e |- ( ph -> N e. 9o ) $.
    $( Identity law for the ` _K3 ` function.  Corollary 15.9(3) of
       [TakeutiZaring] p. 156.  (Contributed by BTernaryTau, 24-Nov-2026.) $)
    k3j $p |- ( ph -> ( _K3 ` ( _J ` <. A , B , N >. ) ) = N ) $=
      ( cotp cj cfv ck1 wceq ck2 ck3 k1k2k3j simp3d ) ABCDHIJZKJBLQMJCLQNJDLABC
      DEFGOP $.
  $}

  ${
    $d A n x y $.
    $( An upper bound on the value of ` _J0 ` .  (Contributed by BTernaryTau,
       12-Oct-2026.) $)
    j0le $p |- ( A e. On -> ( _J0 ` <. ( _K1 ` A ) , ( _K2 ` A ) >. ) C_ A ) $=
      ( vx vy vn con0 wcel cfv cop ccj0 c9o comu co wss 9on mp2an coa cv adantl
      a1i wceq ck1 ck2 j0on wa c0 wne k39o ne0ii wb on0eln0 ax-mp mpbir omword2
      ck3 mpan2 omcl onelon oaword1 cotp cj jk1k2k3 cvv k1on ovexd opeq1 fveq2d
      k2on oveq2d oveq1d opeq2 oveq2 df-j mpt3fvot2d eqtrd sseqtrrid sstrid ) A
      EFZAUAGZAUBGZHZIGZJWAKLZAWAEFZJEFZWAWBMZVTUCZNWCWDUDUEJFZWEWGJUEUFZAUNGZJ
      AUGZUHWDWGWHUINJUJUKULWAJUMUOOVQWBWIPLZWBAWBEFZWIEFZWBWKMWDWCWLNWFJWAUPOW
      DWIJFZWMNWJJWIUQOWBWIUROVQAVRVSWIUSUTGWKAVAVQBCDEEJJBQZCQZHZIGZKLZDQZPLZV
      RVSWIUTJVRWPHZIGZKLZWTPLZWBWTPLZWKVBVREFVQAVCSVSEFVQAVGSWNVQWJSVQWBWIPVDV
      RWOTZXEXATVQXGXDWSWTPXGXCWRJKXGXBWQIVRWOWPVEVFVHVIRVSWPTZXFXETVQXHWBXDWTP
      XHWAXCJKXHVTXBIVSWPVRVJVFVHVIRWIWTTWKXFTVQWIWTWBPVKRBCDVLVMVNVOVP $.
  $}

  ${
    $d A n x y $.
    $( A strict upper bound on the value of ` _J0 ` for nonzero values of
       ` _K3 ` .  (Contributed by BTernaryTau, 12-Oct-2026.) $)
    k3n0j0lt $p |- ( ( A e. On /\ (/) e. ( _K3 ` A ) ) ->
        ( _J0 ` <. ( _K1 ` A ) , ( _K2 ` A ) >. ) e. A ) $=
      ( vx vy vn con0 wcel c0 cfv wa c9o cop ccj0 comu co coa 9on mp2an wceq cv
      a1i ck3 ck1 ck2 j0on omcl k39o onelon oaord1 bilani cotp jk1k2k3 cvv k1on
      wb cj k2on ovexd opeq1 fveq2d oveq2d oveq1d adantl opeq2 oveq2 mpt3fvot2d
      df-j eqtrd adantr eleqtrrd wss ne0ii on0eln0 ax-mp mpbir omword2 mpan2 wi
      wne ontr2 mpan mpani mpd ) AEFZGAUAHZFZIZJAUBHZAUCHZKZLHZMNZAFZWJAFZWFWKW
      KWDONZAWEWKWNFZWCWKEFZWDEFZWEWOUNJEFZWJEFZWPPWIUDZJWJUEQWRWDJFZWQPAUFZJWD
      UGQWKWDUHQUIWCAWNRWEWCAWGWHWDUJUOHWNAUKWCBCDEEJJBSZCSZKZLHZMNZDSZONZWGWHW
      DUOJWGXDKZLHZMNZXHONZWKXHONZWNULWGEFWCAUMTWHEFWCAUPTXAWCXBTWCWKWDOUQWGXCR
      ZXMXIRWCXOXLXGXHOXOXKXFJMXOXJXELWGXCXDURUSUTVAVBWHXDRZXNXMRWCXPWKXLXHOXPW
      JXKJMXPWIXJLWHXDWGVCUSUTVAVBWDXHRWNXNRWCWDXHWKOVDVBBCDVFVEVGVHVIWFWJWKVJZ
      WLWMWSWRXQWTPWSWRIGJFZXQXRJGVRZWDJXBVKWRXRXSUNPJVLVMVNWJJVOVPQWCXQWLIWMVQ
      ZWEWSWCXTWTWJWKAVSVTVHWAWB $.
  $}

  $( The value of ` _K1 ` is bounded by its argument.  Part of Proposition
     15.10(1) of [TakeutiZaring] p. 156.  (Contributed by BTernaryTau,
     12-Oct-2026.) $)
  k1le $p |- ( A e. On -> ( _K1 ` A ) C_ A ) $=
    ( con0 wcel ck1 cfv ck2 cun cop ccj0 wss k1on k2on mp2an j0le sstrid unssad
    maxssj0 ) ABCZADEZAFEZARSTGZSTHIEZASBCTBCUAUBJAKALSTQMANOP $.

  $( The value of ` _K2 ` is bounded by its argument.  Part of Proposition
     15.10(1) of [TakeutiZaring] p. 156.  (Contributed by BTernaryTau,
     12-Oct-2026.) $)
  k2le $p |- ( A e. On -> ( _K2 ` A ) C_ A ) $=
    ( con0 wcel ck1 cfv ck2 cun cop ccj0 wss k1on k2on mp2an j0le sstrid unssbd
    maxssj0 ) ABCZADEZAFEZARSTGZSTHIEZASBCTBCUAUBJAKALSTQMANOP $.

  $( The value of ` _K1 ` is strictly bounded by its argument when the value of
     ` _K3 ` is nonzero.  Part of Proposition 15.10(2) of [TakeutiZaring]
     p. 156.  (Contributed by BTernaryTau, 12-Oct-2026.) $)
  k3n0k1lt $p |- ( ( A e. On /\ (/) e. ( _K3 ` A ) ) -> ( _K1 ` A ) e. A ) $=
    ( con0 wcel c0 ck3 cfv wa ck1 ck2 cun cop ccj0 k3n0j0lt wi wss k1on maxssj0
    k2on mp2an adantr onun2i ontr2 mpan mpani mpd onunel mp3an12 simprbda mpdan
    wb ) ABCZDAEFCZGZAHFZAIFZJZACZUNACZUMUNUOKLFZACZUQAMUKUTUQNULUKUPUSOZUTUQUN
    BCZUOBCZVAAPZARZUNUOQSUPBCUKVAUTGUQNUNUOVDVEUAUPUSAUBUCUDTUEUMUQURUOACZUKUQ
    URVFGUJZULVBVCUKVGVDVEUNUOAUFUGTUHUI $.

  $( The value of ` _K2 ` is strictly bounded by its argument when the value of
     ` _K3 ` is nonzero.  Part of Proposition 15.10(2) of [TakeutiZaring]
     p. 156.  (Contributed by BTernaryTau, 12-Oct-2026.) $)
  k3n0k2lt $p |- ( ( A e. On /\ (/) e. ( _K3 ` A ) ) -> ( _K2 ` A ) e. A ) $=
    ( con0 wcel c0 ck3 cfv wa ck1 ck2 cun cop ccj0 k3n0j0lt wi wss k1on maxssj0
    k2on mp2an adantr onun2i ontr2 mpan mpani mpd onunel mp3an12 simplbda mpdan
    wb ) ABCZDAEFCZGZAHFZAIFZJZACZUOACZUMUNUOKLFZACZUQAMUKUTUQNULUKUPUSOZUTUQUN
    BCZUOBCZVAAPZARZUNUOQSUPBCUKVAUTGUQNUNUOVDVEUAUPUSAUBUCUDTUEUMUQUNACZURUKUQ
    VFURGUJZULVBVCUKVGVDVEUNUOAUFUGTUHUI $.

  ${
    $( Lemma for ~ jltaleph .  (Contributed by BTernaryTau, 16-Oct-2026.) $)
    jltalephlem $p |- ( ( C e. 9o /\ _om ~<_ ( _J0 ` <. A , B >. ) ) ->
        ( ( 9o .o ( _J0 ` <. A , B >. ) ) +o C ) ~~ ( _J0 ` <. A , B >. ) ) $=
      ( c9o wcel com ccj0 cdom wbr wa cen cxp con0 9on mp2an 9onn cfn nnfi entr
      co cop cfv comu j0on omxpen elexi fvex xpcomen entri fict mp2b domtr mpan
      coa c0 wne c8o csuc df-9o nsuceq0 eqnetri ccrd cdm onenon infxpabs mpanl1
      ax-mp mpanr1 mpdan sylancr ensym sylan2 cdju omcl oneli onadju simpr elnn
      domentr mpan2 3syl sylan infdjuabs mp3an2i syl2an2r adantl syl2anc ) CDEZ
      FABUAZGUBZHIZJDWJUCTZCUNTZWLKIZWLWJKIZWMWJKIWKWHFWLHIZWNWKWOWPWKWLWJDLZKI
      WQWJKIZWOWLDWJLZWQDMEZWJMEZWLWSKINWIUDZDWJUEODWJDFPUFWIGUGUHUIWKDWJHIZWRD
      FHIZWKXCDFEZDQEXDPDRDUJUKDFWJULUMWKDUOUPZXCWRDUQURUOUSUQUTVAWJVBVCZEZWKXF
      XCJWRXAXHXBWJVDVGWJDVEVFVHVIWLWQWJSVJZWOWKWJWLKIWPWLWJVKFWJWLVSVLVIWHWMWL
      CVMZKIZWPXJWLKIZWNWHWLMEZCMEXKWTXAXMNXBDWJVNOZDCNVOWLCVPVJWLXGEZWHWPJWPCW
      LHIZXLXMXOXNWLVDVGWHWPVQWHCFHIZWPXPWHCFEZCQEXQWHXEXRPCDVRVTCRCUJWACFWLULW
      BWLCWCWDWMXJWLSWEVLWKWOWHXIWFWMWLWJSWG $.
  $}

  ${
    $d A n x y $.  $d B n x y $.  $d C n x y $.  $d D n x y $.
    $( The value of ` _J ` is less than an aleph if its first two arguments are
       less than that aleph.  Proposition 15.11 of [TakeutiZaring] p. 156.
       (Contributed by BTernaryTau, 16-Oct-2026.) $)
    jltaleph $p |- ( ( A e. ( aleph ` D ) /\ B e. ( aleph ` D ) /\ C e. 9o ) ->
        ( _J ` <. A , B , C >. ) e. ( aleph ` D ) ) $=
      ( cale cfv wcel c9o ccj0 com wa comu co coa wceq con0 adantr wn wbr wb vx
      vy vn w3a cop cj cv cvv alephon oneli 3ad2ant1 3ad2ant2 simp3 ovexd opeq1
      cotp fveq2d oveq2d oveq1d adantl opeq2 oveq2 mpt3fvot2d anim1ci alephfnon
      df-j c0 cdm fndmi eleq2i ndmfv sylnbir nel02 syl con4i wss alephgeom 9onn
      bilani nnmcl mpan elnn mpan2 nnacl syl2an sseldd syl2anc eqeltrd csdm cen
      cdom j0on cfn onfin notbid ccrd onenon infinfnum bitr3d ax-mp jltalephlem
      sylan2b 3ad2antl3 eqbrtrd j0ltaleph sylancr mpbid 3adant3 ensdomtr mpbird
      alephsdom jon pm2.61dan ) ADEFZGZBXNGZCHGZUDZABUEZIFZJGZABCUPZUFFZXNGZXRY
      AKZYCHXTLMZCNMZXNXRYCYGOZYAXRUAUBUCPPHHUAUGZUBUGZUEZIFZLMZUCUGZNMZABCUFHA
      YJUEZIFZLMZYNNMZYFYNNMZYGUHXOXPAPGXQXNADUIZUJUKXPXOBPGXQXNBUUAUJULXOXPXQU
      MZXRYFCNUNAYIOZYSYOOXRUUCYRYMYNNUUCYQYLHLUUCYPYKIAYIYJUOUQURUSUTBYJOZYTYS
      OXRUUDYFYRYNNUUDXTYQHLUUDXSYPIBYJAVAUQURUSUTCYNOYGYTOXRCYNYFNVBUTUAUBUCVF
      VCZQYEYAXQKZDPGZYGXNGXRXQYAUUBVDXRUUGYAXOXPUUGXQUUGXOUUGRXNVGOZXORUUGDEVH
      ZGUUHUUIPDPEVEVIVJDEVKVLXNAVMVNVOZUKQUUFUUGKJXNYGUUGJXNVPUUFDVQVSUUFYGJGZ
      UUGYAYFJGZCJGZUUKXQHJGZYAUULVRHXTVTWAXQUUNUUMVRCHWBWCYFCWDWEQWFWGWHXRYARZ
      KZYDYCXNWISZUUPYCXTWJSXTXNWISZUUQUUPYCYGXTWJXRYHUUOUUEQXQXOUUOYGXTWJSZXPU
      UOXQJXTWKSZUUSXTPGZUUOUUTTXSWLZUVAXTWMGZRZUUOUUTUVAUVCYAXTWNWOUVAXTWPVHGU
      VDUUTTXTWQXTWRVNWSWTABCXAXBXCXDXRUURUUOXOXPUURXQXOXPKXTXNGZUURABDXEXOUVEU
      URTZXPXOUVAUUGUVFUVBUUJXTDXKXFQXGXHQYCXTXNXIWGXRYDUUQTZUUOXOXPUVGXQXOYCPG
      UUGUVGYBXLUUJYCDXKXFUKQXJXM $.
  $}

  ${
    $d A x $.
    $( The value of ` _FL ` when the value of ` _K3 ` is zero.  Part of
       Proposition 15.14 of [TakeutiZaring] p. 158.  (Contributed by
       BTernaryTau, 17-Oct-2026.) $)
    fnlfvk30 $p |- ( ( A e. On /\ ( _K3 ` A ) = (/) ) ->
        ( _FL ` A ) = ( _FL " A ) ) $=
      ( vx con0 wcel ck3 cfv c0 wceq wa cfnl cres cvv cdm crn adantr adantl wss
      cv eqtrd mpan ck1 ck2 cotp cgdlopc cif cmpt cima tfr2 eqid dmeq onss tfr1
      df-fnl fndmi sseq2i ssdmres bitr3i ad2antrr fveq2d simplr iftrued eqtr4di
      sylib rneq df-ima wfun wfn fnfun ax-mp resfunexg funimaexg fvmptd2 ) ACDZ
      AEFZGHZIZAJFZJAKZBLBRZMZEFZGHZVSNZWAVTUAFVSFVTUBFVSFUCUDFZUEZUFZFZJAUGZVM
      VQWGHVOAJWFBUMZUHOVPBVRWEWHLWFLWFUIVPVSVRHZIZWEWCWHWKWBWCWDWKWAVNGWKVTAEW
      KVTVRMZAWJVTWLHVPVSVRUJPVMWLAHZVOWJVMACQZWMAUKWNAJMZQWMWOCACJJWFWIULZUNUO
      AJUPUQVCURSUSVMVOWJUTSVAWJWCWHHVPWJWCVRNWHVSVRVDJAVEVBPSVMVRLDZVOJVFZVMWQ
      JCVGWRWPCJVHVIZJACVJTOVMWHLDZVOWRVMWTWSJACVKTOVLS $.
  $}

  ${
    $d A x $.
    $( The value of ` _FL ` when the value of ` _K3 ` is nonzero.  Part of
       Proposition 15.14 of [TakeutiZaring] p. 158.  (Contributed by
       BTernaryTau, 17-Oct-2026.) $)
    fnlfvk3n0 $p |- ( ( A e. On /\ ( _K3 ` A ) =/= (/) ) ->
        ( _FL ` A ) = ( ~F ` <. ( _K3 ` A ) ,
        ( _FL ` ( _K1 ` A ) ) , ( _FL ` ( _K2 ` A ) ) >. ) ) $=
      ( vx con0 wcel ck3 cfv c0 wa cfnl cvv cdm wceq ck1 ck2 cotp cgdlopc eqtrd
      adantr fveq2d ax-mp wne cres cv crn cif cmpt df-fnl tfr2 eqid dmeq adantl
      wss onss fndmi sseq2i ssdmres bitr3i sylib ad2antrr simplr eqnetrd neneqd
      tfr1 iffalsed simpr fveq12d wb c9o k39o 9on oneli on0eln0 k3n0k1lt fvresd
      sylan2br k3n0k2lt oteq123d wfun wfn fnfun resfunexg mpan fvexd fvmptd2 )
      ACDZAEFZGUAZHZAIFZIAUBZBJBUCZKZEFZGLZWKUDZWMWLMFZWKFZWLNFZWKFZOZPFZUEZUFZ
      FZWFAMFZIFZANFZIFZOZPFZWEWIXDLWGAIXCBUGZUHRWHBWJXBXJJXCJXCUIWHWKWJLZHZXBX
      AXJXMWNWOXAXMWMGXMWMWFGXMWLAEXMWLWJKZAXLWLXNLWHWKWJUJUKWEXNALZWGXLWEACULZ
      XOAUMXPAIKZULXOXQCACIIXCXKVCZUNUOAIUPUQURUSQZSZWEWGXLUTVAVBVDXMWTXIPXMWMW
      FWQXFWSXHXTXMWQXEWJFZXFXMWPXEWKWJWHXLVEZXMWLAMXSSVFWHYAXFLXLWHXEAIWGWEGWF
      DZXEADWFCDZYCWGVGWFVHDYDAVIVHWFVJVKTWFVLTZAVMVOVNRQXMWSXGWJFZXHXMWRXGWKWJ
      YBXMWLANXSSVFWHYFXHLXLWHXGAIWGWEYCXGADYEAVPVOVNRQVQSQWEWJJDZWGIVRZWEYGICV
      SYHXRCIVTTIACWAWBRWHXIPWCWDQ $.
  $}

  ${
    $d x y $.
    $( The order of a constructible set function is a function on the class of
       constructible sets.  (Contributed by BTernaryTau, 25-Nov-2026.) $)
    odlfn $p |- OdL Fn _L $=
      ( vx vy vz cv cfnl cfv wceq con0 crab cint wcel codl cl df-odl fnmpt wrex
      wfn cima wfun cvv cdm ck3 c0 crn ck1 ck2 cotp cgdlopc cif cmpt tfr1 fnfun
      df-fnl ax-mp fvelima mpan df-l eleq2s onintrab2 sylib mprg ) ADEFBDZGZAHI
      JZHKZLMQBMBMVDLHBANOVBMKVCAHPZVEVFVBEHRZMESZVBVGKVFEHQVHECTCDZUAZUBFZUCGV
      IUDVKVJUEFVIFVJUFFVIFUGUHFUIUJCUMUKHEULUNAVBHEUOUPUQURVCAUSUTVA $.
  $}

  ${
    $d A x y $.
    $( The order of a constructible set.  (Contributed by BTernaryTau,
       24-Nov-2026.) $)
    odlval $p |- ( A e. _L -> ( OdL ` A ) = |^| { x e. On | ( _FL ` x ) = A } )
        $=
      ( vy vz cv cfnl cfv wceq con0 crab cint cl codl eqeq2 rabbidv inteqd wcel
      df-odl wrex cima wfun wfn cvv cdm ck3 crn ck1 ck2 cotp cgdlopc cif df-fnl
      c0 cmpt tfr1 fnfun ax-mp fvelima mpan df-l eleq2s onintrab2 sylib fvmpt3
      ) CBAEFGZCEZHZAIJZKZVEBHZAIJZKLMIVFBHZVHVKVLVGVJAIVFBVENOPCARVFLQVGAISZVI
      IQVMVFFITZLFUAZVFVNQVMFIUBVOFDUCDEZUDZUEGZUMHVPUFVRVQUGGVPGVQUHGVPGUIUJGU
      KUNDULUOIFUPUQAVFIFURUSUTVAVGAVBVCVD $.
  $}

  ${
    $d y z $.  $d A x $.
    $( The order of a constructible set is an ordinal.  (Contributed by
       BTernaryTau, 24-Nov-2026.) $)
    odlon $p |- ( OdL ` A ) e. On $=
      ( vx vw vy vz cl wcel codl cfv con0 cv cfnl wceq crab cint wrex cima df-l
      odlval c0 eleq2i wfn wss wb cvv cdm ck3 crn ck1 ck2 cotp cgdlopc cif cmpt
      df-fnl tfr1 ssid fvelimab mp2an sylbb onintrab2 sylib eqeltrd wn fvmptndm
      df-odl 0elon eqeltrdi pm2.61i ) AFGZAHIZJGVJVKBKLIAMZBJNOZJBASVJVLBJPZVMJ
      GVJALJQZGZVNFVOARUALJUBJJUCVPVNUDLCUECKZUFZUGIZTMVQUHVSVRUIIVQIVRUJIVQIUK
      ULIUMUNCUOUPJUQBJJALURUSUTVLBVAVBVCVJVDVKTJDFEKLIDKMEJNOHADEVFVEVGVHVI $.
  $}

  ${
    $d A x $.
    $( Identity law for the order of a constructible set function.  Proposition
       15.19(1) of [TakeutiZaring] p. 160.  (Contributed by BTernaryTau,
       24-Nov-2026.) $)
    fnlodl $p |- ( A e. _L <-> A = ( _FL ` ( OdL ` A ) ) ) $=
      ( vx vy cl wcel codl cfv cfnl wceq con0 crab cint odlval fveq2d wrex cima
      cv df-l crn mp2an eleq2i wfn wss wb cvv cdm ck3 ck1 ck2 cotp cgdlopc cmpt
      c0 df-fnl tfr1 ssid fvelimab sylbb nfcv nfrab1 nfint nffv fveqeq2 onminsb
      cif nfeq1 syl eqtr2d odlon fnima ax-mp eqtr2i eleqtri eleq1 mpbiri impbii
      fnfvelrn ) ADEZAAFGZHGZIZVRVTBQZHGAIZBJKZLZHGZAVRVSWEHBAMNVRWCBJOZWFAIZVR
      AHJPZEZWGDWIARUAHJUBZJJUCWJWGUDHCUECQZUFZUGGZUMIWLSWNWMUHGWLGWMUIGWLGUJUK
      GVEULCUNUOZJUPBJJAHUQTURWCWHBBWFABWEHBHUSBWDWCBJUTVAVBVFWBWEAHVCVDVGVHWAV
      RVTDEVTHSZDWKVSJEVTWPEWOAVIJVSHVQTDWIWPRWKWIWPIWOJHVJVKVLVMAVTDVNVOVP $.
  $}

  ${
    $d x y $.  $d A x $.
    $( The value of ` _FL ` at an ordinal is a subset of the image of that
       ordinal under ` _FL ` .  Proposition 15.20(1) of [TakeutiZaring] p. 160.
       (Contributed by BTernaryTau, 7-Nov-2026.) $)
    fnlssima $p |- ( A e. On -> ( _FL ` A ) C_ ( _FL " A ) ) $=
      ( vx vy cfnl cfv cima wss wceq fveq2 imaeq2 sseq12d con0 wcel c1o cgdlopc
      c0 wa sylan2 cvv fvexd cv ck3 w3o wral wi wo wne word c9o 9on k39o onelon
      wn wb mp2an onordi ord1eln01 ax-mp neanior bitr2i biimp orrd df-3or mpbir
      fnlfvk30 eqimssd a1d ex ck1 ck2 cpr cotp 0lt1o eleq2 ne0i fnlfvk3n0 oteq1
      mpbiri fveq2d adantl eqtrd wtru gdlopcfv1 eqtrdi k3n0k1lt wfn cdm crn cif
      mptru cmpt df-fnl tfr1 simpr fnfvimad syldan k3n0k2lt prssd eqsstrd simp3
      a1i w3a ontr1 mpan 3adant3 rspcdva gldopcgt1ss sseq1d mpbird sstrd imass2
      id k1le syl 3ad2ant1 syld3an3 3exp 3jaod mpi tfis3 ) BUAZDEZDYAFZGZCUAZDE
      ZDYEFZGZADEZDAFZGBCAYAYEHYBYFYCYGYAYEDIYAYEDJKYAAHYBYIYCYJYAADIYAADJKYALM
      ZYAUBEZPHZYLNHZNYLMZUCZYHCYAUDZYDUEZYPYMYNUFZYOUFZYSUMZYOUNZYTYOYLPUGZYLN
      UGQZUUAYLUHYOUUDUNYLUILMYLUIMZYLLMZUJYAUKZUIYLULUOZUPYLUQURYLPYLNUSUTUUBY
      SYOUUAYOVAVBURYMYNYOVCVDYKYMYRYNYOYKYMYRYKYMQZYDYQUUIYBYCYAVEVFVGVHYKYNYR
      YKYNQZYDYQUUJYBYAVIEZDEZYAVJEZDEZVKZYCUUJYBNUULUUNVLZOEZUUOUUJYBYLUULUUNV
      LZOEZUUQYNYKPYLMZYBUUSHZYNUUTPNMZVMYLNPVNVRZUUTYKUUCUVAYLPVOYAVPZRRYNUUSU
      UQHYKYNUURUUPOYLNUULUUNVQVSVTWAUUQUUOHWBUULUUNSSWBUUKDTWBUUMDTWCWJWDYNYKU
      UTUUOYCGUVCYKUUTQUULUUNYCYKUUTUUKYAMZUULYCMYAWEZYKUVEQZLUUKYADDLWFZUVGDBS
      YAWGZUBEZPHYAWHUVJUVIVIEYAEUVIVJEYAEVLOEWIWKBWLWMZXAYAUUKULYKUVEWNWOWPYKU
      UTUUMYAMZUUNYCMYAWQYKUVLQZLUUMYADUVHUVMUVKXAYAUUMULYKUVLWNWOWPWRRWSVGVHYK
      YOYQYDYKYOYQUULDUUKFZGZYDYKYOYQXBYHUVOCYAUUKYEUUKHYFUULYGUVNYEUUKDIYEUUKD
      JKYKYOYQWTYKYOUVEYQYOYKUUTUVEUVBYOUUTVMUUFUVBYOQUUTUEUUHPNYLXCURXDUVFRXEX
      FYKYOUVOXBZYBUVNYCUVPYBUULUVNYKYOYBUULGZUVOYKYOQUVQUUSUULGZYOUVRYKYOUULUU
      NYLSSYOXLUUEYOUUGXAYOUUKDTYOUUMDTXGVTYOYKUUCUVQUVRUNYLNVOYKUUCQYBUUSUULUV
      DXHRXIXEYKYOUVOWTXJYKYOUVNYCGZUVOYKUUKYAGUVSYAXMUUKYADXKXNXOXJXPXQXRXSXT
      $.
  $}

  ${
    $d A x y $.
    $( The image of an ordinal under ` _FL ` is transitive.  Proposition
       15.21(1) of [TakeutiZaring] p. 160.  (Contributed by BTernaryTau,
       23-Nov-2026.) $)
    trfnlima $p |- ( Ord A -> Tr ( _FL " A ) ) $=
      ( vx vy vz word cv cfnl cima wss wral wtr wcel cfv wceq wrex con0 wfn cvv
      wb syl cdm ck3 c0 crn ck1 ck2 cotp cgdlopc cif cmpt tfr1 ordsson fvelimab
      df-fnl sylancr wa ordelon fnlssima imass2 sstrd sseq1 syl5ibcom rexlimdva
      ordelss sylbid ralrimiv dftr3 sylibr ) AEZBFZGAHZIZBVKJVKKVIVLBVKVIVJVKLZ
      CFZGMZVJNZCAOZVLVIGPQAPIVMVQSGDRDFZUAZUBMZUCNVRUDVTVSUEMVRMVSUFMVRMUGUHMU
      IUJDUNUKAULCPAVJGUMUOVIVPVLCAVIVNALUPZVOVKIVPVLWAVOGVNHZVKWAVNPLVOWBIAVNU
      QVNURTWAVNAIWBVKIAVNVDVNAGUSTUTVOVJVKVAVBVCVEVFBVKVGVH $.
  $}

  $( The class of constructible sets is transitive.  Proposition 15.22(1) of
     [TakeutiZaring] p. 161.  (Contributed by BTernaryTau, 23-Nov-2026.) $)
  trl $p |- Tr _L $=
    ( cl wtr cfnl con0 cima word ordon trfnlima ax-mp wceq wb df-l treq mpbir )
    ABZCDEZBZDFQGDHIAPJOQKLAPMIN $.

  ${
    $d ph x $.  $d B x $.  $d A x y $.
    odlltodl.1 $e |- ( ph -> A e. _L ) $.
    odlltodl.2 $e |- ( ph -> B e. _L ) $.
    odlltodl.3 $e |- ( ph -> A e. B ) $.
    $( If one constructible set is a member of another, then its order is less
       than the other constructible set's order.  Proposition 15.23(1) of
       [TakeutiZaring] p. 161.  (Contributed by BTernaryTau, 25-Nov-2026.) $)
    odlltodl $p |- ( ph -> ( OdL ` A ) e. ( OdL ` B ) ) $=
      ( vx vz vy cv cfnl cfv wceq codl wcel con0 wss odlon wa wi fnlssima ax-mp
      cima wrex cl fnlodl sylib eleqtrd sselid wfn cvv cdm ck3 crn ck1 ck2 cotp
      wb c0 cgdlopc cif cmpt df-fnl tfr1 onssi fvelimab mp2an crab cint fveqeq2
      oneli onintss adantl odlval syl sseq1d adantr sylibrd sylan2 simprl ontr2
      impr syl2anc rexlimddv ) AGJZKLBMZBNLZCNLZOZGWHABKWHUCZOZWFGWHUDZAWHKLZWJ
      BWHPOZWMWJQCRZWHUAUBABCWMFACUEOCWMMECUFUGUHUIKPUJWHPQWKWLURKHUKHJZULZUMLZ
      USMWPUNWRWQUOLWPLWQUPLWPLUQUTLVAVBHVCVDWHWOVEGPWHBKVFVGUGAWEWHOZWFSSWGWEQ
      ZWSWIAWSWFWTWSAWEPOZWFWTTWHWEWOVKAXASWFIJZKLBMZIPVHVIZWEQZWTXAWFXETAXCWFI
      WEXBWEBKVJVLVMAWTXEURXAAWGXDWEABUEOWGXDMDIBVNVOVPVQVRVSWBAWSWFVTWGPOWNWTW
      SSWITBRWOWGWEWHWAVGWCWD $.
  $}

  ${
    gdlopcl.1 $e |- ( ph -> (/) e. N ) $.
    gdlopcl.2 $e |- ( ph -> N e. 9o ) $.
    gdlopcl.3 $e |- ( ph -> A e. _L ) $.
    gdlopcl.4 $e |- ( ph -> B e. _L ) $.
    $( Every G&ouml;del operation returns a constructible set when its last two
       arguments are constructible.  Proposition 15.25(1) of [TakeutiZaring]
       p. 161.  (Contributed by BTernaryTau, 25-Nov-2026.) $)
    gdlopcl $p |- ( ph -> ( ~F ` <. N , A , B >. ) e. _L ) $=
      ( vx cotp cgdlopc cfv codl cfnl cl con0 wcel c0 wceq fveq2d ck3 ck1 odlon
      cj ck2 wne jon a1i k3j ne0d eqnetrd fnlfvk3n0 sylancr fnlodl sylib eqtr4d
      k2j oteq3d oteq1d k1j oteq2d 3eqtr3rd eqtr2d cima wfn wss cvv cdm crn cif
      cv cmpt df-fnl tfr1 ssid fnfvima mp3an df-l eleqtrri eqeltrdi ) ADBCJZKLZ
      BMLZCMLZDJZUDLZNLZOAWGWFUALZWFUBLZNLZWFUELZNLZJZKLZWBAWFPQZWHRUFWGWNSWEUG
      ZAWHDRAWCWDDWCPQABUCUHZWDPQACUCUHZFUIZADREUJUKWFULUMAWMWAKAWHBCJWHBWLJWAW
      MACWLWHBACWDNLZWLACOQCWTSHCUNUOAWKWDNAWCWDDWQWRFUQTUPURAWHDBCWSUSABWJWHWL
      ABWCNLZWJABOQBXASGBUNUOAWIWCNAWCWDDWQWRFUTTUPVAVBTVCWGNPVDZONPVEPPVFWOWGX
      BQNIVGIVKZVHZUALZRSXCVIXEXDUBLXCLXDUELXCLJKLVJVLIVMVNPVOWPPPNWFVPVQVRVSVT
      $.
  $}

  ${
    $d ph y $.  $d v w $.  $d A x $.  $d A y $.  $d A z $.
    sslssell.1 $e |- ( ph -> A C_ _L ) $.
    sslssell.2 $e |- ( ph -> A e. V ) $.
    $( Every set of constructible sets has a constructible superset.
       Proposition 15.26(1) of [TakeutiZaring] p. 162.  (Contributed by
       BTernaryTau, 25-Nov-2026.) $)
    sslssell $p |- ( ph -> E. x e. _L A C_ x ) $=
      ( vu vz c0 codl cfv cfnl cl wcel wss cv con0 cvv wceq a1i vy vw cima cuni
      vv csuc cotp cj wrex wfn cdm ck3 crn ck1 ck2 cgdlopc cif cmpt df-fnl tfr1
      ssid fnfvima mp3an df-l eleqtrri wa onssi 0elon word wtru nftru wfun crab
      jon cint df-odl funmpt2 odlon funimassd mptru ssorduni ax-mp wb funimaexg
      sylancr uniexd elong syl mpbiri onsuc 0lt9o maxssj unssbd adantr onsucuni
      odlfn simpr mp3an2ani sselid sseldd mp3an12i sselda fnlodl sylib fnlfvk30
      c9o k3j 3eltr4d ex ssrdv sseq2 rspcev ) AIJCUCZUDZUFZIUGZUHKZLKZMNCXROZCB
      PZOZBMUIXRLQUCZMLQUJZQQOXQQNZXRYBNLGRGPZUKZULKZISYEUMYGYFUNKYEKYFUOKYEKUG
      UPKUQURGUSUTZQVAXPVNZQQLXQVBVCVDVEAUACXRAUAPZCNZYJXRNAYKVFZYJJKZLKZLXQUCZ
      YJXRYCXQQOYLYMXQNYNYONYHXQYIVGYLXOXQYMAXOXQOYKAIXOXQAIXOIIQNAVHTZAXNQNZXO
      QNAYQXNVIZXMQOZYRYSVJHCQJHVKJVLZVJUBMUEPLKUBPSUEQVMVOJUBUEVPVQZTHPZJKQNVJ
      UUBCNVFUUBVRTVSVTZXMWAWBAXNRNYQYRWCAXMRAYTCDNXMRNUUAFJCDWDWEWFXNRWGWHWIXN
      WJWHZIXFNAWKTZWLWMWNYLXMXOYMYSXMXOOUUCXMWOWBJMUJACMOYKYKYMXMNWPEAYKWQMCJY
      JVBWRWSWTQXQLYMVBXAYLYJMNYJYNSACMYJEXBYJXCXDAXRYOSZYKAYDXQULKISUUFYIAIXOI
      YPUUDUUEXGXQXEWEWNXHXIXJYAXSBXRMXTXRCXKXLWE $.
  $}

  ${
    $d x y $.
    $( The class of constructible sets is almost universal.  (Contributed by
       BTernaryTau, 25-Nov-2026.) $)
    lalmuni $p |- A. x ( x C_ _L -> E. y e. _L x C_ y ) $=
      ( cv cl wss wrex wi cvv id wcel vex a1i sslssell ax-gen ) ACZDEZOBCEBDFGA
      PBOHPIOHJPAKLMN $.
  $}


$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Global choice
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d f x $.  $d ph x z $.  $d G f z $.
    gblacfnacd.1 $e |- ( ph -> G Fn _V ) $.
    gblacfnacd.2 $e |- ( ph -> A. z ( z =/= (/) -> ( G ` z ) e. z ) ) $.
    $( If ` G ` is a global choice function, then the Axiom of Choice (in the
       form of the right-hand side of ~ dfac4 ) holds.  Note that ` G ` must be
       a proper class by ~ fndmexb .  This means we cannot show that the
       existence of a class that behaves as a global choice function is
       sufficient because we only have existential quantifiers for sets, not
       (proper) classes.  However, if a class variant of ~ exlimiv were
       available, then it could be used alongside the closed form of this
       theorem to prove that result.  (Contributed by BTernaryTau,
       12-Dec-2024.) $)
    gblacfnacd $p |- ( ph ->
        A. x E. f ( f Fn x /\ A. z e. x ( z =/= (/) -> ( f ` z ) e. z ) ) ) $=
      ( cv wfn c0 wne cfv wcel wi wral wa wex cvv eleq1d imbi2d cres wfun fnfun
      resfunexg elvd 3syl wss fnssres sylancl 19.21bi fvres syl5ibrcom ralrimiv
      ssv jca wceq fneq1 fveq1 ralbidv anbi12d spcedv alrimiv ) ADHZBHZIZCHZJKZ
      VFVCLZVFMZNZCVDOZPZDQBAVLEVDUAZVDIZVGVFVMLZVFMZNZCVDOZPDRVMAERIZEUBZVMRMZ
      FREUCVTWABEVDRUDUEUFAVNVRAVSVDRUGVNFVDUNRVDEUHUIAVQCVDAVQVFVDMZVGVFELZVFM
      ZNZAWECGUJWBVPWDVGWBVOWCVFVFVDEUKSTULUMUOVCVMUPZVEVNVKVRVDVCVMUQWFVJVQCVD
      WFVIVPVGWFVHVOVFVFVCVMURSTUSUTVAVB $.
    $( $j usage 'gblacfnacd' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d ph x z $.  $d f x z $.  $d G f z $.
    gblacfnac2d.1 $e |- ( ph -> G Fn _V ) $.
    gblacfnac2d.2 $e |- ( ph -> A. z ( z =/= (/) -> ( G ` z ) e. z ) ) $.
    $( If ` G ` is a global choice function, then the Axiom of Choice holds.
       This is ~ gblacfnacd expressed using ` CHOICE ` .  (Contributed by
       BTernaryTau, 25-Sep-2026.) $)
    gblacfnac2d $p |- ( ph -> CHOICE ) $=
      ( vf vx cv wfn c0 wne cfv wcel wi wral wa wex wal wac gblacfnacd sylibr
      dfac4 ) AFHZGHZIBHZJKUEUCLUEMNBUDOPFQGRSAGBFCDETGBFUBUA $.
    $( $j usage 'gblacfnac2d' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d A x y $.
    $( Lemma for ~ onvf1od .  (Contributed by BTernaryTau, 2-Dec-2025.) $)
    onvf1odlem1 $p |- ( A e. V -> E. x e. On E. y e. ( R1 ` x ) -. y e. A ) $=
      ( wcel cv wn cr1 cfv con0 wrex cvv wex wral wceq nvel bitri sylibr rexv
      wa wb eleq1 eqcoms mtbii con2i wal eqv alex con2bii ax-1 ralrimiv tz9.13g
      eximi rgen r19.29r r19.29 reximi mpan2 3syl rexcom exancom df-rex 3bitr4i
      syl rexbii sylib ) CDEZBFZCEZGZVHAFZHIZEZTZAJKZBLKZVJBVLKZAJKZVGVJBMZVJAJ
      NZBLKZVPVGCLOZGVSWBVGWBLDEZVGDPWCVGUALCLCDUBUCUDUEWBVSWBVIBUFVSGBCUGVIBUH
      QUIRVSVTBMWAVJVTBVJVJAJVJVKJEUJUKUMVTBSRWAVMAJKZBLNZVPWDBLAVHLULUNWAWETVT
      WDTZBLKVPVTWDBLUOWFVOBLVJVMAJUPUQVDURUSVPVNBLKZAJKVRVNBALJUTWGVQAJVNBMVMV
      JTBMWGVQVJVMBVAVNBSVJBVLVBVCVEQVF $.
    $( $j usage 'onvf1odlem1' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d A z $.  $d G z $.  $d M z $.  $d M v $.  $d A v x y $.
    onvf1odlem2.1 $e |- ( ph -> A. z ( z =/= (/) -> ( G ` z ) e. z ) ) $.
    onvf1odlem2.2 $e |- M = |^| { x e. On | E. y e. ( R1 ` x ) -. y e. A } $.
    onvf1odlem2.3 $e |- N = ( G ` ( ( R1 ` M ) \ A ) ) $.
    $( Lemma for ~ onvf1od .  (Contributed by BTernaryTau, 2-Dec-2025.) $)
    onvf1odlem2 $p |- ( ph -> ( A e. V -> N e. ( ( R1 ` M ) \ A ) ) ) $=
      ( vv wcel cr1 cfv cv c0 wn wrex cdif wne wal con0 onvf1odlem1 crab nfrab1
      cint nfcv nfint nffv nfv nfrexw wceq eleq1w notbid cbvrexvw fveq2 rexeqdv
      bitrid onminsb fveq2i rexeqi sylibr syl wex wss df-rex nss ssdif0 3bitr2i
      wi wa necon3bbii sylib fvex difexi neeq1 id eleq12d imbi12d syl2im eleq1i
      spcv imbitrrdi ) AEINZGOPZEUAZFPZWHNZHWHNADQZRUBZWKFPZWKNZVLZDUCWFWHRUBZW
      JJWFMQZENZSZMWGTZWPWFCQZENZSZCBQZOPZTZBUDTZWTBCEIUEXGWSMXFBUDUFZUHZOPZTZW
      TXFXKBWSBMXJBXIOBOUIBXHXFBUDUGUJUKWSBULUMXFWSMXETXDXIUNZXKXCWSCMXEXAWQUNX
      BWRCMEUOUPUQXLWSMXEXJXDXIOURUSUTVAWSMWGXJGXIOKVBVCVDVEWTWQWGNWSVMMVFWGEVG
      ZSWPWSMWGVHMWGEVIXMWHRWGEVJVNVKVOWOWPWJVLDWHWGEGOVPVQWKWHUNZWLWPWNWJWKWHR
      VRXNWMWIWKWHWKWHFURXNVSVTWAWDWBHWIWHLWCWE $.
    $( $j usage 'onvf1odlem2' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d C r $.  $d G w $.  $d N r $.  $d A r u v $.  $d F r u v $.
    $d r s t w $.  $d s t w x y $.  $d r s t u v $.
    onvf1odlem3.1 $e |- M =
        |^| { x e. On | E. y e. ( R1 ` x ) -. y e. ran w } $.
    onvf1odlem3.2 $e |- N = ( G ` ( ( R1 ` M ) \ ran w ) ) $.
    onvf1odlem3.3 $e |- F = recs ( ( w e. _V |-> N ) ) $.
    onvf1odlem3.4 $e |- B =
        |^| { u e. On | E. v e. ( R1 ` u ) -. v e. ( F " A ) } $.
    onvf1odlem3.5 $e |- C = ( G ` ( ( R1 ` B ) \ ( F " A ) ) ) $.
    $( Lemma for ~ onvf1od .  The value of ` F ` at an ordinal ` A ` .
       (Contributed by BTernaryTau, 2-Dec-2025.) $)
    onvf1odlem3 $p |- ( A e. On -> ( F ` A ) = C ) $=
      ( vt con0 cfv vr vs wcel cres cvv cmpt tfr2 wceq wfun wfn fnfun resfunexg
      tfr1 ax-mp mpan crn cr1 wrex crab cint cdif cima weq eleq1w notbid adantl
      cv wn fveq2 adantr cbvrexdva2 cbvrabv rneq df-ima eqtr4di rexbidv rabbidv
      wb eleq2d eqtrid inteqd fveq2d difeq12d cbvmptv fvexi fvmpt syl eqtrd ) F
      SUCZFITIFUDZCUELUFZTZHFIWKOUGWIWJUEUCZWLHUHIUIZWIWMISUJWNIWKOUMSIUKUNIFSU
      LUOUAWJRVGZUAVGZUPZUCZVHZRUBVGZUQTZURZUBSUSZUTZUQTZWQVAZJTZHUEWKWPWJUHZXG
      GUQTZIFVBZVAZJTHXHXFXKJXHXEXIWQXJXHXDGUQXHXDDVGZXJUCZVHZDEVGZUQTZURZESUSZ
      UTGXHXCXRXHXCXLWQUCZVHZDXPURZESUSXRXBYAUBESUBEVCZWSXTRDXAXPRDVCZWSXTVRYBY
      CWRXSRDWQVDVEVFYBXAXPUHYCWTXOUQVIVJVKVLXHYAXQESXHXTXNDXPXHXSXMXHWQXJXLXHW
      QWJUPXJWPWJVMIFVNVOZVSVEVPVQVTWAPVOWBYDWCWBQVOCUAUELXGCUAVCZLKUQTZCVGZUPZ
      VAZJTXGNYEYIXFJYEYFXEYHWQYEKXDUQYEKBVGYHUCZVHZBAVGZUQTZURZASUSZUTXDMYEYOX
      CYEYOWOYHUCZVHZRXAURZUBSUSXCYNYRAUBSAUBVCZYKYQBRYMXABRVCZYKYQVRYSYTYJYPBR
      YHVDVEVFYSYMXAUHYTYLWTUQVIVJVKVLYEYRXBUBSYEYQWSRXAYEYPWRYEYHWQWOYGWPVMZVS
      VEVPVQVTWAVTWBUUAWCWBVTWDHXKJQWEWFWGWH $.
    $( $j usage 'onvf1odlem3' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d B z $.  $d G z $.  $d G w $.  $d w x y $.  $d F t z $.  $d ph s t v $.
    $d F t u v $.  $d F r s v $.
    onvf1odlem4.1 $e |- ( ph -> A. z ( z =/= (/) -> ( G ` z ) e. z ) ) $.
    onvf1odlem4.2 $e |- M =
        |^| { x e. On | E. y e. ( R1 ` x ) -. y e. ran w } $.
    onvf1odlem4.3 $e |- N = ( G ` ( ( R1 ` M ) \ ran w ) ) $.
    onvf1odlem4.4 $e |- F = recs ( ( w e. _V |-> N ) ) $.
    onvf1odlem4.5 $e |- B =
        |^| { u e. On | E. v e. ( R1 ` u ) -. v e. ( F " t ) } $.
    onvf1odlem4.6 $e |- C = ( G ` ( ( R1 ` B ) \ ( F " t ) ) ) $.
    $( Lemma for ~ onvf1od .  If the range of ` F ` does not exist, then it
       must equal the universe.  (Contributed by BTernaryTau, 4-Dec-2025.) $)
    onvf1odlem4 $p |- ( ph -> ( -. ran F e. _V -> ran F = _V ) ) $=
      ( vs vr crn cvv wceq wcel wn cv wal wi eqv wex exnal wa crnk cfv wss wral
      con0 wrex cr1 wfn wb cmpt tfr1 fvelrnb ax-mp onvf1odlem3 adantl cima cdif
      wfun vex funimaex onvf1odlem2 eldifad adantr eqeltrd rankr1ai onvf1odlem1
      fnfun crab cint onintrab2 eleq1i bitr4i mpbi oneli fveq2 rexeqdv onnminsb
      mpi eleq2i dfral2 3imtr4g mpcom imassrn sseli ralimi syl 2fveq3 syl5ibcom
      raleqdv rexlimdva biimtrid imp df-ral sylib 19.21bi con3d rankon ssrankr1
      3syl imbitrrdi impancom ralrimiv sseq2 ralbidv rspcev mpan bndrank expcom
      exlimiv sylbir sylnbi com12 con1d ) AKUCZUDUEZYHUDUFZYIUGAYJYIFUHZYHUFZFU
      IZAYJUJZFYHUKYMUGYLUGZFULYNYLFUMYOYNFAYOYJAYOUNZUAUHZUOUPZYKUOUPZUQZUAYHU
      RZYRUBUHZUQZUAYHURZUBUSUTZYJYPYTUAYHAYQYHUFZYOYTAUUFUNZYOYKYRVAUPZUFZUGZY
      TUUGUUIYLUUGUUIYLUJZFUUGYLFUUHURZUUKFUIAUUFUULUUFHUHZKUPZYQUEZHUSUTZAUULK
      USVBZUUFUUPVCKEUDNVDRVEZHUSYQKVFVGAUUOUULHUSAUUMUSUFZUNZYLFUUNUOUPZVAUPZU
      RZUUOUULUUTUUNIVAUPZUFUVAIUFZUVCUUTUUNJUVDUUSUUNJUEABCEFGUUMIJKLMNPQRSTVH
      VIAJUVDUFUUSAJUVDKUUMVJZAUVFUDUFZJUVDUVFVKUFKVLZUVGUUQUVHUURUSKWAVGKUUMHV
      MVNVGZAGFDUVFLIJUDOSTVOWLVPVQVRUUNIVSUVEYKUVFUFZFUVBURZUVCUVAUSUFZUVEUVKI
      UVAUVJUGZFGUHZVAUPZUTZGUSUTZIUSUFZUVGUVQUVIGFUVFUDVTVGUVQUVPGUSWBWCZUSUFU
      VRUVPGWDIUVSUSSWEWFWGWHUVLUVAUVSUFUVMFUVBUTZUGUVEUVKUVPUVTGUVAUVNUVAUEUVM
      FUVOUVBUVNUVAVAWIWJWKIUVSUVASWMUVJFUVBWNWOWPUVJYLFUVBUVFYHYKKUUMWQWRWSWTX
      MUUOYLFUVBUUHUUNYQVAUOXAXCXBXDXEXFYLFUUHXGXHXIXJYRUSUFYTUUJVCYQXKYKYRFVMX
      LVGXNXOXPYSUSUFUUAUUEYKXKUUDUUAUBYSUSUUBYSUEUUCYTUAYHUUBYSYRXQXRXSXTUBUAY
      HYAXMYBYCYDYEYFYG $.
    $( $j usage 'onvf1odlem4' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d G z $.  $d G w $.  $d ph t v $.  $d w x y $.  $d F t u v z $.
    onvf1od.1 $e |- ( ph -> A. z ( z =/= (/) -> ( G ` z ) e. z ) ) $.
    onvf1od.2 $e |- M = |^| { x e. On | E. y e. ( R1 ` x ) -. y e. ran w } $.
    onvf1od.3 $e |- N = ( G ` ( ( R1 ` M ) \ ran w ) ) $.
    onvf1od.4 $e |- F = recs ( ( w e. _V |-> N ) ) $.
    $( If ` G ` is a global choice function, then ` F ` is a bijection from the
       ordinals to the universe.  This is the ZFC version of (1 ` -> ` 2) in
       ~ https://tinyurl.com/hamkins-gblac .  (Contributed by BTernaryTau,
       5-Dec-2025.) $)
    onvf1od $p |- ( ph -> F : On -1-1-onto-> _V ) $=
      ( vt vv vu con0 cvv wcel wn wf1 crn wceq wf1o wf ccnv wfun wfn cmpt dffn2
      tfr1 mpbi cv cfv cima wral wa wrex crab cint cdif eqid onvf1odlem3 adantl
      cr1 fnfun vex funimaex mp2b onvf1odlem2 eldifbd adantr eqneltrd ralrimiva
      mpi fvex eldif mpbiran ralbii tz7.48-2 sylbir df-f1 biimpri sylancr onprc
      f1f1orn f1of1 3syl f1dmex sylan stoic1a mpan2 onvf1odlem4 dff1o5 sylanbrc
      syl mpd ) AQRFUAZFUBZRUCZQRFUDAQRFUEZFUFUGZWRFQUHZXAFERIUIMUKZQFUJULANUMZ
      FUNZFXEUOZSTZNQUPZXBAXHNQAXEQSZUQXFOUMXGSTOPUMVEUNURPQUSUTZVEUNZXGVAZGUNZ
      XGXJXFXNUCABCEOPXEXKXNFGHIKLMXKVBZXNVBZVCVDAXNXGSTXJAXNXLXGAXGRSZXNXMSXCF
      UGXQXDQFVFFXENVGVHVIAPODXGGXKXNRJXOXPVJVOVKVLVMVNXIXFRXGVASZNQUPXBXRXHNQX
      RXFRSXHXEFVPXFRXGVQVRVSNRFXDVTWAWPWRXAXBUQQRFWBWCWDZAWSRSZTZWTAQRSZTYAWEA
      XTYBAQWSFUAZXTYBAWRQWSFUDYCXSQRFWFQWSFWGWHQWSRFWIWJWKWLABCDEOPNXKXNFGHIJK
      LMXOXPWMWQQRFWNWO $.
    $( $j usage 'onvf1od' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d R w z $.  $d R t u v $.  $d F w x y z $.  $d F u v x y $.
    $d F s t u v $.  $d F r s t u $.
    vonf1wev.1 $e |- R = { <. x , y >. | ( F ` x ) e. ( F ` y ) } $.
    $( If ` F ` maps the universe one-to-one into the ordinals, then ` R `
       well-orders the universe.  This is the ZFC version of (6 ` -> ` 3) which
       can be used in place of (7 ` -> ` 3) in
       ~ https://tinyurl.com/hamkins-gblac .  Note that in NBG set theory the
       antecedent would be something like ` A. X E. F F : X -1-1-> On ` , but
       since we cannot quantify over classes, we instead consider only the case
       ` X = _V ` which is sufficient for this proof.  (Contributed by
       BTernaryTau, 11-Jun-2026.) $)
    vonf1wev $p |- ( F : _V -1-1-> On -> R We _V ) $=
      ( vw vz vt vv vu vs cvv con0 cv weq wral c0 cfv wcel fveq2 vr wf1 wfr wbr
      w3o wwe wne wn wrex wi wal wss cima f1f fimassd wa cdm f1dm ineq1d neeq1d
      inv1 ineqcomi neeq1i bitr2di biimpa imadisjlnd onssmin syl2an2r ex eleq1d
      cin vex eleq2d brab notbii ffvelcdmda elvd ontri1 syl2anc bitr4id ralbidv
      wb wfn f1fn sseq2 ralima sylancl bitr4d rexbidv wceq sseq1 rexima sylibrd
      alrimiv df-fr biantrur imbi1i albii bitr4i sylibr oneltri 3orcomb biimpri
      ssv sylib a1i f1veqaeq mpanr12 3orim123d mpd ralrimivw dfwe2 sylanbrc ) L
      MDUBZLCUCZFNZGNZCUDZFGOZXQXPCUDZUEZGLPZFLPLCUFXNHNZQUGZINZJNZCUDZUHZIYCPZ
      JYCUIZUJZHUKZXOXNYKHXNYDUANZKNZULZKDYCUMZPZUAYPUIZYJXNYDYRXNYPMULYDYPQUGY
      RXNLMDYCLMDUNZUOXNYDUPDYCXNYDDUQZYCVKZQUGZXNUUBLYCVKZQUGYDXNUUAUUCQXNYTLY
      CLMDURUSUTUUCYCQYCLYCYCVAVBVCVDVEVFUAKYPVGVHVIXNYJYFDRZYNULZKYPPZJYCUIZYR
      XNYIUUFJYCXNYIUUDYEDRZULZIYCPZUUFXNYHUUIIYCXNYHUUHUUDSZUHZUUIYGUUKANZDRZB
      NZDRZSZUUHUUPSUUKABYEYFCIVLJVLAIOUUNUUHUUPUUMYEDTVJBJOUUPUUDUUHUUOYFDTVME
      VNVOXNUUDMSZUUHMSZUUIUULWBXNUURJXNLMYFDYSVPVQXNUUSIXNLMYEDYSVPVQUUDUUHVRV
      SVTWAXNDLWCZYCLULZUUFUUJWBLMDWDZYCXDZUUEUUIKILYCDYNUUHUUDWEWFWGWHWIXNUUTU
      VAYRUUGWBUVBUVCYQUUFUAJLYCDYMUUDWJYOUUEKYPYMUUDYNWKWAWLWGWHWMWNXOUVAYDUPZ
      YJUJZHUKYLHJILCWOYKUVEHYDUVDYJUVAYDUVCWPWQWRWSWTXNYBFLXNYAGLXNXPDRZXQDRZS
      ZUVFUVGWJZUVGUVFSZUEZYAXNUVHUVJUVIUEZUVKXNUVFMSZUVGMSZUVLXNUVMFXNLMXPDYSV
      PVQXNUVNGXNLMXQDYSVPVQUVFUVGXAVSUVHUVJUVIXBXEXNUVHXRUVIXSUVJXTUVHXRUJXNXR
      UVHUUQUVFUUPSUVHABXPXQCFVLZGVLZAFOUUNUVFUUPUUMXPDTVJBGOUUPUVGUVFUUOXQDTVM
      EVNXCXFXNXPLSXQLSUVIXSUJUVOUVPLMXPXQDXGXHUVJXTUJXNXTUVJUUQUVGUUPSUVJABXQX
      PCUVPUVOAGOUUNUVGUUPUUMXQDTVJBFOUUPUVFUVGUUOXPDTVMEVNXCXFXIXJXKXKFGLCXLXM
      $.
    $( $j usage 'vonf1wev' avoids 'ax-rep' 'ax-pow' 'ax-reg' 'ax-inf' 'ax-inf2'
       'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d F x y $.
    vonf1owev.1 $e |- R = { <. x , y >. | ( F ` x ) e. ( F ` y ) } $.
    $( If ` F ` is a bijection from the universe to the ordinals, then ` R `
       well-orders the universe.  This is the ZFC version of (2 ` -> ` 3) in
       ~ https://tinyurl.com/hamkins-gblac .  (Contributed by BTernaryTau,
       6-Dec-2025.)  (Proof shortened by BTernaryTau, 11-Jun-2026.) $)
    vonf1owev $p |- ( F : _V -1-1-onto-> On -> R We _V ) $=
      ( cvv con0 wf1o wf1 wwe f1of1 vonf1wev syl ) FGDHFGDIFCJFGDKABCDELM $.
    $( $j usage 'vonf1owev' avoids 'ax-rep' 'ax-pow' 'ax-reg' 'ax-inf'
       'ax-inf2' 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d R w z $.  $d R t u v $.  $d F w x y z $.  $d F u v x y $.
    $d F s t u v $.  $d F r s t u $.
    vonf1owevOLD.1 $e |- R = { <. x , y >. | ( F ` x ) e. ( F ` y ) } $.
    $( Obsolete version of ~ vonf1owev as of 11-Jun-2026.  (Contributed by
       BTernaryTau, 6-Dec-2025.)  (Proof modification is discouraged.)
       (New usage is discouraged.) $)
    vonf1owevOLD $p |- ( F : _V -1-1-onto-> On -> R We _V ) $=
      ( vw vz vt vv vu vs cvv con0 cv weq wral c0 cfv wcel fveq2 vr wfr wbr w3o
      wf1o wwe wne wn wrex wi wal wss cima f1of fimassd wa cdm cin f1odm ineq1d
      neeq1d inv1 ineqcomi neeq1i bitr2di biimpa imadisjlnd onssmin syl2an2r ex
      vex eleq1d eleq2d brab notbii ffvelcdmda elvd syl2anc bitr4id ralbidv wfn
      wb ontri1 f1ofn ssv sseq2 ralima sylancl bitr4d rexbidv wceq sseq1 rexima
      sylibrd alrimiv df-fr biantrur imbi1i albii bitr4i sylibr oneltri 3orcomb
      sylib biimpri a1i wf1 f1of1 f1veqaeq mpanr12 3orim123d ralrimivw sylanbrc
      syl mpd dfwe2 ) LMDUEZLCUBZFNZGNZCUCZFGOZXTXSCUCZUDZGLPZFLPLCUFXQHNZQUGZI
      NZJNZCUCZUHZIYFPZJYFUIZUJZHUKZXRXQYNHXQYGUANZKNZULZKDYFUMZPZUAYSUIZYMXQYG
      UUAXQYSMULYGYSQUGUUAXQLMDYFLMDUNZUOXQYGUPDYFXQYGDUQZYFURZQUGZXQUUELYFURZQ
      UGYGXQUUDUUFQXQUUCLYFLMDUSUTVAUUFYFQYFLYFYFVBVCVDVEVFVGUAKYSVHVIVJXQYMYID
      RZYQULZKYSPZJYFUIZUUAXQYLUUIJYFXQYLUUGYHDRZULZIYFPZUUIXQYKUULIYFXQYKUUKUU
      GSZUHZUULYJUUNANZDRZBNZDRZSZUUKUUSSUUNABYHYICIVKJVKAIOUUQUUKUUSUUPYHDTVLB
      JOUUSUUGUUKUURYIDTVMEVNVOXQUUGMSZUUKMSZUULUUOWBXQUVAJXQLMYIDUUBVPVQXQUVBI
      XQLMYHDUUBVPVQUUGUUKWCVRVSVTXQDLWAZYFLULZUUIUUMWBLMDWDZYFWEZUUHUULKILYFDY
      QUUKUUGWFWGWHWIWJXQUVCUVDUUAUUJWBUVEUVFYTUUIUAJLYFDYPUUGWKYRUUHKYSYPUUGYQ
      WLVTWMWHWIWNWOXRUVDYGUPZYMUJZHUKYOHJILCWPYNUVHHYGUVGYMUVDYGUVFWQWRWSWTXAX
      QYEFLXQYDGLXQXSDRZXTDRZSZUVIUVJWKZUVJUVISZUDZYDXQUVKUVMUVLUDZUVNXQUVIMSZU
      VJMSZUVOXQUVPFXQLMXSDUUBVPVQXQUVQGXQLMXTDUUBVPVQUVIUVJXBVRUVKUVMUVLXCXDXQ
      UVKYAUVLYBUVMYCUVKYAUJXQYAUVKUUTUVIUUSSUVKABXSXTCFVKZGVKZAFOUUQUVIUUSUUPX
      SDTVLBGOUUSUVJUVIUURXTDTVMEVNXEXFXQLMDXGZUVLYBUJZLMDXHUVTXSLSXTLSUWAUVRUV
      SLMXSXTDXIXJXNUVMYCUJXQYCUVMUUTUVJUUSSUVMABXTXSCUVSUVRAGOUUQUVJUUSUUPXTDT
      VLBFOUUSUVIUVJUURXSDTVMEVNXEXFXKXOXLXLFGLCXPXM $.
    $( $j usage 'vonf1owevOLD' avoids 'ax-rep' 'ax-pow' 'ax-reg' 'ax-inf'
       'ax-inf2' 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d R w x y z $.
    wevgblacfn.1 $e |- G =
        ( z e. _V |-> U. { y e. z | A. x e. z -. x R y } ) $.
    $( If ` R ` is a well-ordering of the universe, then ` G ` is a global
       choice function.  Here ` G ` maps each set ` z ` to its minimal element
       with respect to ` R ` (except when ` z ` is the empty set, in which case
       it is mapped to the empty set, though this is only done for
       convenience).  This is the ZFC version of (3 ` -> ` 1) in
       ~ https://tinyurl.com/hamkins-gblac .  (Contributed by BTernaryTau,
       29-Jun-2025.) $)
    wevgblacfn $p |- ( R We _V ->
        ( G Fn _V /\ A. z ( z =/= (/) -> ( G ` z ) e. z ) ) ) $=
      ( vw cvv cv c0 wcel wral crab cuni wceq eleq2 eqtrdi wa wex syl wwe wi wn
      wfn wne cfv wal wbr raleq anbi12d rabbidva2 unieqd rab0 unieqi uni0 eqtri
      0ex eqeltrdi adantl wrex wreu wss w3a ssv jctl jctil 3anass sylibr sylan2
      vex wereu csn vsnid mpbiri elrabi unieq unisnv eximi reusn df-rex 3imtr4i
      eleq1 biimparc rexlimiva elexd pm2.61dane ralrimivw fnmpt sylancr eqeltrd
      jca fvmpt2 ex alrimiv ) HDUAZEHUDZCIZJUEZWQEUFZWQKZUBZCUGWOAIBIZDUHUCZAWQ
      LZBWQMZNZHKZCHLWPWOXGCHWOXGWQJWQJOZXGWOXHXFJHXHXFXCAJLZBJMZNZJXHXEXJXHXDX
      IBWQJXHXBWQKXBJKXDXIWQJXBPXCAWQJUIUJUKULXKJNJXJJXIBUMUNUOUPQUQURUSWOWRRZX
      FWQXLXFGIZOZGWQUTZXFWQKZXLXDBWQVAZXOWRWOWQHKZWQHVBZWRVCZXQWRXRXSWRRZRXTWR
      YAXRWRXSWQVDVECVJZVFXRXSWRVGVHBAHWQDHVKVIXEXMVLZOZGSXMWQKZXNRZGSXQXOYDYFG
      YDYEXNYDXMXEKZYEYDYGXMYCKGVMXEYCXMPVNXDBXMWQVOTYDXFYCNXMXEYCVPGVQQWKVRXDB
      GWQVSXNGWQVTWATXNXPGWQXNXPYEXFXMWQWBWCWDTZWEWFWGCHXFEHFWHTWOXACWOWRWTXLWS
      XFWQXLXRXPWSXFOYBYHCHXFWQEFWLWIYHWJWMWNWK $.
    $( $j usage 'wevgblacfn' avoids 'ax-rep' 'ax-pow' 'ax-un' 'ax-reg' 'ax-inf'
       'ax-inf2' 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d R w z $.  $d F w x y z $.
    vonf1osev.1 $e |- R = { <. x , y >. | ( F ` x ) e. ( F ` y ) } $.
    $( If ` F ` is a bijection from the universe to the ordinals, then ` R ` is
       a set-like well-ordering of the universe.  This is the ZFC version of (2
       ` -> ` 4) which can be used in place of (3 ` -> ` 4) in
       ~ https://tinyurl.com/hamkins-gblac .  This proof takes advantage of the
       fact that the well-order constructed in (2 ` -> ` 3) is also set-like.
       (Contributed by BTernaryTau, 8-Jun-2026.) $)
    vonf1osev $p |- ( F : _V -1-1-onto-> On -> ( R We _V /\ R Se _V ) ) $=
      ( vw vz cvv con0 wf1o wse cep cv wbr cfv wral wcel vex weq fveq2 wwe wiso
      vonf1owev wb eleq1d eleq2d brab fvex epeli bitr4i rgen2w df-isom mpbiran2
      epse isose mpbiri sylbir jca ) HIDJZHCUAHCKZABCDEUCUSHICLDUBZUTVAUSFMZGMZ
      CNZVBDOZVCDOZLNZUDZGHPFHPVHFGHHVDVEVFQZVGAMZDOZBMZDOZQVEVMQVIABVBVCCFRGRA
      FSVKVEVMVJVBDTUEBGSVMVFVEVLVCDTUFEUGVEVFVCDUHUIUJUKFGHICLDULUMVAUTILKIUNH
      ICLDUOUPUQUR $.
    $( $j usage 'vonf1osev' avoids 'ax-pow' 'ax-reg' 'ax-inf' 'ax-inf2' 'ax-ac'
       'ax-ac2'; $)
  $}

  ${
    $d w x y z $.  $d R w x y $.
    wevsev.1 $e |- S = { <. x , y >. | ( ( rank ` x ) e. ( rank ` y ) \/
        ( ( rank ` x ) = ( rank ` y ) /\ x R y ) ) } $.
    $( If ` R ` is a well-ordering of the universe, then ` S ` is a set-like
       well-ordering of the universe.  This is the ZFC version of (3 ` -> ` 4)
       in ~ https://tinyurl.com/hamkins-gblac .  (Contributed by BTernaryTau,
       18-Sep-2026.) $)
    wevsev $p |- ( R We _V -> ( S We _V /\ S Se _V ) ) $=
      ( vz vw cvv wwe wse cv crnk cfv wceq crab wral wss wi ssv wess syl rankse
      ax-mp ralrimivw werankwe2 wbr jctir ) HCIZHDIZHDJUHFKLMGKLMNFHOZCIZGHPUIU
      HUKGHUJHQUHUKRUJSUJHCTUCUDABFGHCDEUEUAAKBKCUFABHDEUBUG $.
    $( $j usage 'wevsev' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    wevonprcf1o.1 $e |- F = OrdIso ( R , A ) $.
    $( If ` R ` is a set-like well-ordering of the universe and ` A ` is a
       proper class, then ` F ` is a bijection from the ordinals to ` A ` .
       This is the ZFC version of (4 ` -> ` 5) in
       ~ https://tinyurl.com/hamkins-gblac .  (Contributed by BTernaryTau,
       9-Jun-2026.) $)
    wevonprcf1o $p |- ( ( R We _V /\ R Se _V /\ -. A e. _V ) ->
        F : On -1-1-onto-> A ) $=
      ( cvv wwe wse wcel wn w3a con0 cep wiso wf1o wss wi ssv wess ax-mp sess2
      id 3anim123i ordtypeon isof1o 3syl ) EBFZEBGZAEHIZJABFZABGZUHJKALBCMKACNU
      FUIUGUJUHUHAEOZUFUIPAQZAEBRSUKUGUJPULAEBTSUHUAUBABCDUCKALBCUDUE $.
    $( $j usage 'wevonprcf1o' avoids 'ax-pow' 'ax-reg' 'ax-inf' 'ax-inf2'
       'ax-ac' 'ax-ac2'; $)
  $}

  ${
    vonf1oonf1.1 $e |- H = ( F |` A ) $.
    $( If ` F ` is a bijection from the universe to the ordinals, then ` H `
       maps ` A ` one-to-one into the ordinals.  This is the ZFC version of (5
       ` -> ` 6) in ~ https://tinyurl.com/hamkins-gblac .  Note that in NBG set
       theory the antecedent would be something like
       ` A. X ( -. X e. _V -> E. F F : X -1-1-onto-> On ) ` , but since we
       cannot quantify over classes, we instead consider only the case
       ` X = _V ` which is sufficient for this proof.  This theorem can also be
       viewed as (2 ` -> ` 6).  (Contributed by BTernaryTau, 10-Jun-2026.) $)
    vonf1oonf1 $p |- ( F : _V -1-1-onto-> On -> H : A -1-1-> On ) $=
      ( cvv con0 wf1o cres wf1 wss f1of1 ssv f1ssres sylancl f1eq1 ax-mp sylibr
      wceq wb ) EFBGZAFBAHZIZAFCIZTEFBIAEJUBEFBKALEFABMNCUARUCUBSDAFCUAOPQ $.
    $( $j usage 'vonf1oonf1' avoids 'ax-rep' 'ax-pow' 'ax-un' 'ax-reg' 'ax-inf'
       'ax-inf2' 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d ph z $.  $d w z $.  $d F w x y $.
    vonf1onprcf1ac.1 $e |- ( ph -> F : _V -1-1-> On ) $.
    vonf1onprcf1ac.2 $e |- ( ph -> -. A e. _V ) $.
    vonf1onprcf1ac.3 $e |- I = ( `' ( F |` A ) o. H ) $.
    vonf1onprcf1ac.4 $e |- H = OrdIso ( _E , ( F " A ) ) $.
    $( If ` F ` maps the universe one-to-one into the ordinals and ` A ` is a
       proper class, then ` I ` maps the ordinals one-to-one into ` A ` and the
       Axiom of Choice holds.  This is the ZFC version of (6 ` -> ` 7) in
       ~ https://tinyurl.com/hamkins-gblac .  Note that in NBG set theory the
       first hypothesis would be something like
       ` ph -> A. X E. F F : X -1-1-> On ` , but since we cannot quantify over
       classes, we instead consider only the case ` X = _V ` which is
       sufficient for this proof.  (Contributed by BTernaryTau,
       22-Jun-2026.) $)
    vonf1onprcf1ac $p |- ( ph -> ( I : On -1-1-> A /\ CHOICE ) ) $=
      ( vz vw vx vy con0 wf1o cvv syl cep wwe cv wf1 wac cres ccnv ccom wss ssv
      cima f1ores sylancl f1ocnv wiso wn wf f1f fimassd wi f1preimaex mp3an2 ex
      wcel mtod epweon wess mpi wse epse ordtypeon sylan syl2anc f1oco wceq a1i
      isof1o f1oeq1d mpbird f1of1 wex wal cfv copab eqid vonf1wev ax-mp cxp cin
      3syl weinxp vex xpex inex2 weeq1 spcev sylbi alrimiv dfac8 sylibr jca ) A
      NBEUAZUBANBEOZWSAWTNBCBUCZUDZDUEZOZACBUHZBXBOZNXEDOZXDABXEXAOZXFAPNCUAZBP
      UFZXHFBUGZPNBCUIUJBXEXAUKQANXERRDULZXGAXENUFZXEPVAZUMZXLAPNCBAXIPNCUNFPNC
      UOQUPAXNBPVAZGAXIXNXPUQFXIXNXPXIXJXNXPXKPNBCPURUSUTQVBXMXERSZXOXLXMNRSXQV
      CXENRVDVEXQXERVFXOXLXEVGXERDIVHUSVIVJNXERRDVNQNXEBXBDVKVJANBEXCEXCVLAHVMV
      OVPNBEVQQAJTZKTZSZKVRZJVSUBAYAJAXRLTCVTMTCVTVALMWAZSZYAAXIPYBSZYCFLMYBCYB
      WBWCXRPUFYDYCUQXRUGXRPYBVDWDWGYCXRYBXRXRWEZWFZSZYAXRYBWHXTYGKYFYEYBXRXRJW
      IZYHWJWKXRXSYFWLWMWNQWOJKWPWQWR $.
    $( $j usage 'vonf1onprcf1ac' avoids 'ax-reg' 'ax-inf' 'ax-inf2' 'ax-ac'
       'ax-ac2'; $)
  $}

  ${
    $d A y $.  $d W y $.  $d r x y $.  $d B w x y $.  $d B v w y $.
    onprcf1acwevdlem1.1 $e |- W = { r | E. x e. On
        ( r C_ ( ( R1 ` x ) X. ( R1 ` x ) ) /\ r We ( R1 ` x ) ) } $.
    $( Lemma for ~ onprcf1acwevd and ~ prconf1acwevd .  (Contributed by
       BTernaryTau, 10-Sep-2026.) $)
    onprcf1acwevdlem1 $p |- ( ( A C_ W /\ B e. On /\
        A. y e. A -. y We ( R1 ` B ) ) -> A e. _V ) $=
      ( vw vv wss con0 wcel cr1 cv wwe wn w3a cvv wi wa cfv wral cxp wex 19.28v
      cab df-ral anbi2i bitr4i df-3an albii 3bitr4ri nfa1 nfcv pm2.27 3anim123d
      wal idd wrex simp1 ssel2 vex wceq sseq1 weeq1 anbi12d rexbidv elab2 sylib
      expcom syl5 ontri1 biimprd r1ord3 3impia wess syl con3d com23 syl5d con4d
      3expia jctild impancom imp adantld r1ord2 fvex id sqxpeqd weeq2 3anbi123d
      sseq2d spcev 3expib syli rexlimdva 3anbi23d exbidv elab imbitrrdi 3adant1
      sylcom syldc sps ssrd sylbi abweex ax-mp ssex ) CEJZDKLZDMUAZBNZOZPZBCUBZ
      QZCHNZXMJZINZXSXSUCZJZXSYAOZQZHUDZIUFZJZCRLXRXKXLXNCLZXPSZQZBUQZYHXKXLTZY
      JTZBUQZYMXQTZYLXRYOYMYJBUQZTYPYMYJBUEXQYQYMXPBCUGUHUIYKYNBXKXLYJUJUKXKXLX
      QUJULYLBCYGYKBUMBCUNBYGUNYKYIXNYGLZSBYIYKXKXLXPQZYRYIXKXKXLXLYJXPYIXKURYI
      XLURYIXPUOUPYIYSXNANZMUAZUUAUCZJZUUAXNOZTZAKUSZYRYSXKYIUUFXKXLXPUTXKYIUUF
      XKYITXNELUUFCEXNVAFNZUUBJZUUAUUGOZTZAKUSUUFFXNEBVBZUUGXNVCZUUJUUEAKUULUUH
      UUCUUIUUDUUGXNUUBVDUUAUUGXNVEVFVGGVHVIVJVKXLXPUUFYRSXKXLXPTZUUFXTXNYBJZXS
      XNOZQZHUDZYRUUMUUEUUQAKUUEUUMYTKLZTZXLYTDLZTZUUQUUSUUDUVAUUCUUMUURUUDUVAS
      ZXLUURXPUVBXLUURXPUVBXLUURXPQZUUDUUTXLUVCUUTUUDXLUURXPUUTPZUUDPZSXLUURTZU
      VDDYTJZXPUVEUVFUVGUVDDYTVLVMUVFUVGXPUVEXLUURUVGXPUVESXLUURUVGQZUUDXOUVHXM
      UUAJZUUDXOSXLUURUVGUVIDYTVNVOXMUUAXNVPVQVRWBVSVTVOWAXLUURXPUTWCWBWDWEWFUV
      AUUAXMJZUUEUUQSXLUUTUVJYTDWGWEUVJUUCUUDUUQUUPUVJUUCUUDQHUUAYTMWHXSUUAVCZX
      TUVJUUNUUCUUOUUDXSUUAXMVDUVKYBUUBXNUVKXSUUAUVKWIWJWMXSUUAXNWKWLWNWOVQWPWQ
      YFUUQIXNUUKYAXNVCZYEUUPHUVLYCUUNYDUUOXTYAXNYBVDXSYAXNVEWRWSWTXAXBXCXDXEXF
      XGCYGXMRLYGRLDMWHHXMRIXHXIXJVQ $.
  $}

  ${
    $d ph u y $.  $d F u w $.  $d S q t z $.  $d F q w y z $.  $d q t w y z $.
    $d q t v y z $.
    onprcf1acwevdlem2.1 $e |- R = { <. y , z >. | ( ( rank ` y ) e.
        ( rank ` z ) \/ ( ( rank ` y ) = ( rank ` z ) /\ y S z ) ) } $.
    onprcf1acwevdlem2.2 $e |- S =
        ( F ` |^| { w e. On | ( F ` w ) We ( R1 ` suc ( rank ` y ) ) } ) $.
    onprcf1acwevdlem2.3 $e |- ( ( ph /\ u e. On ) ->
        E. w e. On ( F ` w ) We ( R1 ` u ) ) $.
    $( Lemma for ~ onprcf1acwevd and ~ prconf1acwevd .  (Contributed by
       BTernaryTau, 16-Sep-2026.) $)
    onprcf1acwevdlem2 $p |- ( ph -> R We _V ) $=
      ( vv cv crnk cfv cr1 wwe con0 wceq cvv vq vt csuc wrex wal crab wcel wral
      rankon onsuci ralrimiva eqidd fveq2 weeq12d rexbidv rspcv mpsyl wss wi wn
      alrimiv vex rankr1 simprbi eqcoms rgenw rabss mpbir cint nfcv nfrab1 nffv
      nfint nfcxfr nfwe eqtr4di onminsb wess alimi fveq2d rabbidv inteqd suceqd
      ralv suceq werankwe sylbir 3syl ) ABMZNOZUCZPOZDMZHOZQZDRUDZBUELMZNOZWJSZ
      LTUFZGQZBUEZTFQZAWPBWKRUGAEMZPOZWNQZDRUDZERUHWPWJWIUIUJAXGERKUKXGWPEWKRXD
      WKSZXFWODRXHXEWLWNWNXHWNULXDWKPUMUNUOUPUQVAWPXABWTWLURZWPWLGQZXAXIWSWQWLU
      GZUSZLTUHXLLTXKWJWRWJWRSWQWJPOUGUTXKWQWJLVBVCVDVEVFWSLTWLVGVHWOXJDDWLGDGW
      ODRUFZVIZHOZJDXNHDHVJDXMWODRVKVMVLVNDWLVJVOWMXNSZWLWLWNGXPWNXOGWMXNHUMJVP
      XPWLULUNVQWTWLGVRUQVSXBXABTUHXCXABWDBCLUAUBTGFUAMZUCZPOZWNQZDRUFZVIZHOZUB
      MZNOZUCZPOZWNQZDRUFZVIZHOZIXQWJSZYCXOGYLYBXNHYLYAXMYLXTWODRYLXSWLWNWNYLWN
      ULYLXRWKPXQWJWEVTUNWAWBVTJVPYDWISZYKXOGYMYJXNHYMYIXMYMYHWODRYMYGWLWNWNYMW
      NULYMYFWKPYMYEWJYDWINUMWCVTUNWAWBVTJVPWFWGWH $.
  $}

  ${
    $d S z $.  $d W u $.  $d ph v y $.  $d u v x $.  $d r u x $.  $d F w y z $.
    $d F u v w $.
    onprcf1acwevd.1 $e |- ( ph -> ( -. W e. _V -> F : On -1-1-> W ) ) $.
    onprcf1acwevd.2 $e |- ( ph -> CHOICE ) $.
    onprcf1acwevd.3 $e |- W = { r | E. x e. On
        ( r C_ ( ( R1 ` x ) X. ( R1 ` x ) ) /\ r We ( R1 ` x ) ) } $.
    onprcf1acwevd.4 $e |- R = { <. y , z >. | ( ( rank ` y ) e. ( rank ` z ) \/
        ( ( rank ` y ) = ( rank ` z ) /\ y S z ) ) } $.
    onprcf1acwevd.5 $e |- S =
        ( F ` |^| { w e. On | ( F ` w ) We ( R1 ` suc ( rank ` y ) ) } ) $.
    $( If ` F ` maps the ordinals one-to-one into the proper class ` W ` and
       the Axiom of Choice holds, then ` R ` well-orders the universe.  This is
       the ZFC version of (7 ` -> ` 3) in ~ https://tinyurl.com/hamkins-gblac .
       Note that in NBG set theory the first hypothesis would be something like
       ` ( ph -> A. X ( -. X e. _V -> E. F F : On -1-1-> X ) ) ` , but since we
       cannot quantify over classes, we instead consider only the case
       ` X = W ` which is sufficient for this proof.  (Contributed by
       BTernaryTau, 16-Sep-2026.) $)
    onprcf1acwevd $p |- ( ph -> R We _V ) $=
      ( vu con0 wcel wn cvv vv cv cr1 cfv wwe crn wrex wral onprc wf1 acwer1prc
      wa wf1o wac syl mpd f1f1orn f1of1 3syl f1dmex sylan ex mtoi adantr wss wi
      wf f1f frnd onprcf1acwevdlem1 3expia mtod dfrex2 sylibr wb wfn ffnd weeq1
      rexrn mpbid onprcf1acwevdlem2 ) ACDEUAFGHNOAUAUBZQRZULZWBUCUDZPUBZUEZPHUF
      ZUGZWEEUBHUDZUEZEQUGZWDWGSPWHUHZSWIWDWMWHTRZAWNSWCAWNQTRZUIAWNWOAQWHHUJZW
      NWOAQIHUJZQWHHUMWPAITRSZWQAUNWRLBIJMUKUOKUPZQIHUQQWHHURUSQWHTHUTVAVBVCVDA
      WHIVEZWCWMWNVFAQIHAWQQIHVGWSQIHVHUOZVIWTWCWMWNBPWHWBIJMVJVKVAVLWGPWHVMVNA
      WIWLVOZWCAHQVPXBAQIHXAVQWGWKPEQHWEWFWJVRVSUOVDVTWA $.
    $( $j usage 'onprcf1acwevd' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d S z $.  $d W u $.  $d ph v y $.  $d u v x $.  $d r u x $.  $d F w y z $.
    $d F u v w $.
    prconf1acwevd.1 $e |- ( ph -> ( -. W e. _V -> F : W -1-1-> On ) ) $.
    prconf1acwevd.2 $e |- ( ph -> CHOICE ) $.
    prconf1acwevd.3 $e |- W = { r | E. x e. On
        ( r C_ ( ( R1 ` x ) X. ( R1 ` x ) ) /\ r We ( R1 ` x ) ) } $.
    prconf1acwevd.4 $e |- R = { <. y , z >. | ( ( rank ` y ) e. ( rank ` z ) \/
        ( ( rank ` y ) = ( rank ` z ) /\ y S z ) ) } $.
    prconf1acwevd.5 $e |- S = ( `' F `
        |^| { w e. On | ( `' F ` w ) We ( R1 ` suc ( rank ` y ) ) } ) $.
    $( If ` F ` maps the proper class ` W ` one-to-one into the ordinals and
       the Axiom of Choice holds, then ` R ` well-orders the universe.
       (Contributed by BTernaryTau, 16-Sep-2026.) $)
    prconf1acwevd $p |- ( ph -> R We _V ) $=
      ( vu cv con0 wrex 3syl vv ccnv wcel wa crn wss cr1 cfv wwe wf1 wf cvv wac
      wn acwer1prc syl mpd f1f frn adantr wral ssid onprcf1acwevdlem1 mp3an1 ex
      nsyli impcom dfrex2 sylibr wb wf1o wceq f1f1orn f1ocnv f1ofo forn rexeqdv
      wfo wfn f1ofn weeq1 rexrn bitr3d mpbid ssrexv sylc onprcf1acwevdlem2 ) AC
      DEUAFGHUBZNOAUAQZRUCZUDZHUEZRUFZWIUGUHZEQWHUHZUIZEWLSZWPERSAWMWJAIRHUJZIR
      HUKWMAIULUCZUNZWRAUMWTLBIJMUOUPZKUQZIRHURIRHUSTUTWKWNPQZUIZPISZWQWKXDUNPI
      VAZUNZXEWJAXGWJXFWSAWJXFWSIIUFWJXFWSIVBBPIWIIJMVCVDVEXAVFVGXDPIVHVIAXEWQV
      JWJAXDPWHUEZSZXEWQAXDPXHIAWLIWHVKZWLIWHVRXHIVLAWRIWLHVKXJXBIRHVMIWLHVNTZW
      LIWHVOWLIWHVPTVQAXJWHWLVSXIWQVJXKWLIWHVTXDWPPEWLWHWNXCWOWAWBTWCUTWDWPEWLR
      WEWFWG $.
    $( $j usage 'prconf1acwevd' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d D z $.  $d A x z $.  $d A w y $.  $d F x z $.  $d F w y $.
    vonf1oonfo.1 $e |- H =
        ( x e. On |-> if ( ( F ` x ) e. A , ( F ` x ) , D ) ) $.
    vonf1oonfo.2 $e |- D = ( F ` |^| { y e. On | ( F ` y ) e. A } ) $.
    $( If ` F ` is a bijection from the ordinals to the universe and ` A ` is
       non-empty, then ` H ` maps the ordinals onto ` A ` .  This is the ZFC
       version of (5 ` -> ` 8) in ~ https://tinyurl.com/hamkins-gblac , though
       it neglects to specify that ` A ` must be non-empty.  Note that in NBG
       set theory the antecedent would be something like
       ` A. X ( -. X e. _V -> E. F F : X -1-1-onto-> On ) ` , but since we
       cannot quantify over classes, we instead consider only the case
       ` X = _V ` which is sufficient for this proof.  This theorem can also be
       viewed as (2 ` -> ` 8).  (Contributed by BTernaryTau, 11-Jun-2026.) $)
    vonf1oonfo $p |- ( ( F : On -1-1-onto-> _V /\ A =/= (/) ) ->
        H : On -onto-> A ) $=
      ( vz vw con0 cvv wa wceq cv cfv wcel wrex elvd eleq1 wf1o wne crn wfo cif
      c0 cab rnmpt wn w3a iffalse 3ad2ant3 wex n0 19.42v f1ofo foelcdmi r19.41v
      syl biimpar reximi sylbir sylan exlimiv sylan2b crab cint nfcv nfint nffv
      nfrab1 nfel1 fveq2 eleq1d onminsb eqeltrid 3adant3 3expia iftrue pm2.61d2
      eqeltrd id syl5ibrcom rexlimdvw abssdv eqsstrid wss wral fveqeq2 f1ocnvdm
      f1ocnvfv2 rspcedvdw iftrued simpl eqtr2d reximdv syl5com ralrimiv ssabral
      ccnv expcom sylibr sseqtrrdi adantr eqssd fvex fvexi fnmpti df-fo mpbiran
      wfn ifex ) KLEUAZCUFUBZMZFUCZCNZKCFUDZXOXPCXOXPIOZAOZEPZCQZYADUEZNZAKRZIU
      GZCAIKYCFGUHZXOYEICXOYDXSCQZAKXOYHYDYCCQZXOYBYIXMXNYBUIZYIXMXNYJUJYCDCYJX
      MYCDNXNYBYADUKULXMXNDCQZYJXOBOZEPZCQZBKRZYKXNXMJOZCQZJUMZYOJCUNXMYRMXMYQM
      ZJUMYOXMYQJUOYSYOJXMYMYPNZBKRZYQYOXMKLEUDZUUAKLEUPUUBUUAJBKLEYPUQSUSUUAYQ
      MYTYQMZBKRYOYTYQBKURUUCYNBKYTYNYQYMYPCTUTVAVBVCVDVBVEYODYNBKVFZVGZEPZCHYN
      UUFCQBBUUFCBUUEEBEVHBUUDYNBKVKVIVJVLYLUUENYMUUFCYLUUEEVMVNVOVPUSVQWAVRYBY
      CYACYBYADVSYBWBWAVTXSYCCTWCWDWEWFXMCXPWGXNXMCYFXPXMYEICWHCYFWGXMYEICXMYAX
      SNZAKRYHYEXMUUGXSEWTPZEPXSNZAUUHKXTUUHXSEWIXMUUHKQIKLXSEWJSXMUUIIKLXSEWKS
      WLYHUUGYDAKUUGYHYDUUGYHMZYCYAXSUUJYBYADUUGYBYHYAXSCTUTWMUUGYHWNWOXAWPWQWR
      YEICWSXBYGXCXDXEXRFKXKXQAKYCFYBYADXTEXFDUUEEHXGXLGXHKCFXIXJXB $.
    $( $j usage 'vonf1oonfo' avoids 'ax-rep' 'ax-pow' 'ax-un' 'ax-reg' 'ax-inf'
       'ax-inf2' 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d F u $.  $d H x y $.  $d F v w z $.  $d H u v w $.
    onvfowev.1 $e |- R = { <. x , y >. | ( H ` x ) e. ( H ` y ) } $.
    onvfowev.2 $e |- H = ( z e. _V |-> |^| ( `' F " { z } ) ) $.
    $( If ` F ` maps the ordinals onto the universe, then ` R ` well-orders the
       universe.  This is the ZFC version of (8 ` -> ` 3) in
       ~ https://tinyurl.com/hamkins-gblac .  Note that in NBG set theory the
       antecedent would be something like
       ` A. X ( X =/= (/) -> E. F F : On -onto-> X ) ` , but since we cannot
       quantify over classes, we instead consider only the case ` X = _V `
       which is sufficient for this proof.  (Contributed by BTernaryTau,
       12-Jun-2026.) $)
    onvfowev $p |- ( F : On -onto-> _V -> R We _V ) $=
      ( vv vw vu con0 cvv cv wceq csn cima cint wcel wa wfo wf1 wwe wf cfv wral
      wi ccnv wss c0 wne cdm cnvimass fofn fndmd sseqtrid crn vex forn inisegn0
      eleqtrrid sylib oninton syl2anc adantr fmptd wfun wbr wex fofun fvexd a1i
      cmpt imaeq2d inteqd adantl fvmptdv2 onint eqeltrd eleq1 syl5ibrcom jctild
      sneq mpi imp anbi12d spcedv ex wb elinisegg el2v anbi12i imbitrdi w3a weu
      exbii funeu 3adant3 3simpc wal breq2 simprbi 19.21bbi sylc 3expib exlimdv
      eu4 sylsyld ralrimivw dff13 sylanbrc vonf1wev syl ) LMEUAZMLFUBZMDUCXNMLF
      UDINZFUEZJNZFUEZOZXPXROZUGZJMUFZIMUFXOXNCMEUHZCNZPZQZRZLFXNYHLSZYEMSXNYGL
      UIYGUJUKZYIXNEULZYGLEYFUMXNLELMEUNUOZUPXNYEEUQZSYJXNYEMYMCURLMEUSZVAYEEUT
      VBYGVCVDZVEHVFXNYCIMXNYBJMXNEVGZXTKNZXPEVHZYQXREVHZTZKVIZYALMEVJXNXTYQYDX
      PPZQZSZYQYDXRPZQZSZTZKVIZUUAXNXTUUIXNXTTZUUHXQUUCSZXQUUFSZTZKMXQUUJXPFVKX
      NXTUUMXNXTUULUUKXNUULXTXSUUFSXNXSUUFRZUUFXNFCMYHVMOZXSUUNOHXNCXRYHUUNMFLX
      RMSXNJURZVLXNYIYEXROZYOVEUUQYHUUNOXNUUQYGUUFUUQYFUUEYDYEXRWCVNVOVPVQWDXNU
      UFLUIUUFUJUKZUUNUUFSXNYKUUFLEUUEUMYLUPXNXRYMSUURXNXRMYMUUPYNVAXREUTVBUUFV
      RVDVSXQXSUUFVTWAXNXQUUCRZUUCXNUUOXQUUSOHXNCXPYHUUSMFLXPMSXNIURZVLXNYIYEXP
      OZYOVEUVAYHUUSOXNUVAYGUUCUVAYFUUBYDYEXPWCVNVOVPVQWDXNUUCLUIUUCUJUKZUUSUUC
      SXNYKUUCLEUUBUMYLUPXNXPYMSUVBXNXPMYMUUTYNVAXPEUTVBUUCVRVDVSWBWEYQXQOUUDUU
      KUUGUULYQXQUUCVTYQXQUUFVTWFWGWHUUHYTKUUDYRUUGYSUUDYRWIIKEXPYQMMWJWKUUGYSW
      IJKEXRYQMMWJWKWLWPWMYPYTYAKYPYRYSYAYPYRYSWNYRIWOZYTYAYPYRUVCYSIYQXPEWQWRY
      PYRYSWSUVCYTYAUGZIJUVCYRIVIUVDJWTIWTYRYSIJXPXRYQEXAXGXBXCXDXEXFXHXIXIIJML
      FXJXKABDFGXLXM $.
    $( $j usage 'onvfowev' avoids 'ax-rep' 'ax-pow' 'ax-reg' 'ax-inf' 'ax-inf2'
       'ax-ac' 'ax-ac2'; $)
  $}

  $( If ` F ` maps ` A ` one-to-one into the ordinals, then either ` A ` can be
     mapped one-to-one into the ordinals (by ` F ` ), or the ordinals can be
     mapped one-to-one into ` A ` .  This is the ZFC version of (6 ` -> ` 9) in
     ~ https://tinyurl.com/hamkins-gblac .  The proof is trivial but is
     included for completeness.  (Contributed by BTernaryTau, 16-Sep-2026.) $)
  onf1onf1or $p |- ( F : A -1-1-> On ->
      ( F : A -1-1-> On \/ H : On -1-1-> A ) ) $=
    ( con0 wf1 orc ) ADBEDACEF $.
  $( $j usage 'onf1onf1or' avoids 'ax-ac' 'ax-ac2'; $)

  ${
    $d ph y $.  $d A z $.  $d f v $.  $d r x $.  $d F w y z $.  $d I w y z $.
    $d W w y z $.
    onf1oracwevd.1 $e |- ( ph -> ( F : W -1-1-> On \/ H : On -1-1-> W ) ) $.
    onf1oracwevd.2 $e |- ( ph ->
        A. v ( E. f f : v -1-1-> On \/ E. h h : On -1-1-> v ) ) $.
    onf1oracwevd.3 $e |- W = { r | E. x e. On
        ( r C_ ( ( R1 ` x ) X. ( R1 ` x ) ) /\ r We ( R1 ` x ) ) } $.
    onf1oracwevd.4 $e |- R = { <. y , z >. | ( ( rank ` y ) e. ( rank ` z ) \/
        ( ( rank ` y ) = ( rank ` z ) /\ y A z ) ) } $.
    onf1oracwevd.5 $e |- A =
        ( I ` |^| { w e. On | ( I ` w ) We ( R1 ` suc ( rank ` y ) ) } ) $.
    onf1oracwevd.6 $e |- I = if ( F : W -1-1-> On , `' F , H ) $.
    $( If ` F ` maps the proper class ` W ` one-to-one into the ordinals or
       ` H ` maps the ordinals one-to-one into the proper class ` W ` , and if
       every set can either be mapped one-to-one into the ordinals or have the
       ordinals mapped one-to-one into it, then ` R ` well-orders the universe.
       This is the ZFC version of (9 ` -> ` 3) in
       ~ https://tinyurl.com/hamkins-gblac .  Note that in NBG set theory the
       first two hypotheses would be replaced by something like
       ` ( ph -> A. X ( E. F F : X -1-1-> On \/ E. H H : On -1-1-> X ) ) ` .
       However, we cannot quantify over classes, so we split this into the case
       where ` X ` is a set and the case where ` X ` is the proper class ` W `
       which together are sufficient for this proof.  (Contributed by
       BTernaryTau, 16-Sep-2026.) $)
    onf1oracwevd $p |- ( ph -> R We _V ) $=
      ( con0 wf1 cvv wwe wa cv crnk cfv wcel wceq csuc cr1 ccnv crab cint copab
      wbr wo wn simpr a1d wac wex wal wi onprc f1dmex elvd mto orel2 ax-mp sylg
      nex dfac15 sylibr adantr eqid prconf1acwevd wb iftrue eqtrid fveq1d eqidd
      weeq12d rabbidv inteqd fveq12d breqd anbi2d orbi2d opabbidv adantl mpbird
      cif orcanai iffalse f1eq1 syl onprcf1acwevd pm2.61dan ) ANUBKUCZUDHUEZAXB
      UFZXCUDCUGZUHUIZDUGZUHUIZUJZXFXHUKZXEXGXFULUMUIZEUGZKUNZUIZUEZEUBUOZUPZXM
      UIZURZUFZUSZCDUQZUEZXDBCDEYBXRKNOXDXBNUDUJUTZAXBVAVBAVCXBAFUGZUBIUGUCIVDZ
      FVEVCAYFUBYEJUGZUCZJVDZUSZYFFQYIUTYJYFVFYHJYHUBUDUJZVGYHYKFUBYEUDYGVHVIVJ
      VNYIYFVKVLVMFIVOVPZVQRYBVRXRVRVSXBXCYCVTAXBUDUDHYBXBHXIXJXEXGGURZUFZUSZCD
      UQYBSXBYOYACDXBYNXTXIXBYMXSXJXBGXRXEXGXBGXKXLMUIZUEZEUBUOZUPZMUIXRTXBYSXQ
      MXMXBMXBXMLWOZXMUAXBXMLWAWBZXBYRXPXBYQXOEUBXBXKXKYPXNXBXLMXMUUAWCXBXKWDWE
      WFWGWHWBWIWJWKWLWBXBUDWDWEWMWNAXBUTZUFZBCDEHGMNOUUCUBNMUCZYDUUCUUDUBNLUCZ
      AXBUUEPWPUUBUUDUUEVTZAUUBMLUKUUFUUBMYTLUAXBXMLWQWBUBNMLWRWSWMWNVBAVCUUBYL
      VQRSTWTXA $.
    $( $j usage 'onf1oracwevd' avoids 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    onprcf1of1orad.1 $e |- ( ph -> F : On -1-1-onto-> _V ) $.
    onprcf1of1orad.2 $e |- ( ph -> ( -. B e. _V -> H : On -1-1-onto-> B ) ) $.
    onprcf1of1orad.3 $e |- ( ph -> -. B e. _V ) $.
    onprcf1of1orad.4 $e |- I = ( H o. ( `' F |` A ) ) $.
    $( If ` F ` is a bijection from the ordinals to the universe and ` H ` is a
       bijection from the ordinals to the proper class ` B ` , then ` I ` maps
       ` A ` one-to-one into ` B ` .  This is the ZFC version of (5 ` -> ` 10)
       in ~ https://tinyurl.com/hamkins-gblac in the case where one of the
       classes is a proper class.  See ~ onprcf1of1orbd for the case where
       neither class is a proper class, and see ~ onprcf1of1ord for a theorem
       that covers both cases.  Note that in NBG set theory the first two
       hypotheses would be replaced by something like
       ` ( ph -> A. X ( -. X e. _V -> E. F F : On -1-1-onto-> X ) ) ` .
       However, we cannot quantify over classes, so we split this into the case
       where ` X ` is the universe and the case where ` X ` is an arbitrary
       proper class ` B ` which together are sufficient for this proof.
       (Contributed by BTernaryTau, 17-Sep-2026.) $)
    onprcf1of1orad $p |- ( ph -> I : A -1-1-> B ) $=
      ( ccnv cres ccom wf1 con0 wf1o cvv wcel wn f1of1 mpd syl wss f1ssres 3syl
      f1ocnv ssv sylancl f1co syl2anc wceq wb f1eq1 ax-mp sylibr ) ABCEDKZBLZMZ
      NZBCFNZAOCENZBOUQNZUSAOCEPZVAACQRSVCIHUAOCETUBAOQDPQOUPPZVBGOQDUFVDQOUPNB
      QUCVBQOUPTBUGQOBUPUDUHUEBOCEUQUIUJFURUKUTUSULJBCFURUMUNUO $.
    $( $j usage 'onprcf1of1orad' avoids 'ax-rep' 'ax-pow' 'ax-un' 'ax-reg'
       'ax-inf' 'ax-inf2' 'ax-ac' 'ax-ac2'; $)
  $}

  ${
    $d ph x $.  $d ph z $.  $d A x $.  $d A f $.  $d A h $.  $d B f $.
    $d B h $.  $d i z $.  $d F i $.  $d B x y $.
    onprcf1of1orbd.1 $e |- ( ph -> F : On -1-1-onto-> _V ) $.
    onprcf1of1orbd.2 $e |- ( ph -> A e. V ) $.
    onprcf1of1orbd.3 $e |- ( ph -> B e. W ) $.
    $( If ` F ` is a bijection from the ordinals to the universe and both ` A `
       and ` B ` are sets, then either ` A ` can be mapped one-to-one into
       ` B ` or ` B ` can be mapped one-to-one into ` A ` .  This is the ZFC
       version of (5 ` -> ` 10) in ~ https://tinyurl.com/hamkins-gblac in the
       case where neither class is a proper class.  See ~ onprcf1of1orad for
       the case where one of the classes is a proper class, and see
       ~ onprcf1of1ord for a theorem that covers both cases.  Note that in NBG
       set theory the first hypothesis would be replaced by something like
       ` ( ph -> A. X ( -. X e. _V -> E. F F : On -1-1-onto-> X ) ) ` , but
       since we cannot quantify over classes, we instead consider only the case
       ` X = _V ` which is sufficient for this proof.  (Contributed by
       BTernaryTau, 17-Sep-2026.) $)
    onprcf1of1orbd $p |- ( ph ->
        ( E. f f : A -1-1-> B \/ E. h h : B -1-1-> A ) ) $=
      ( vz vi vx cdom wbr cv wf1 con0 cvv vy wo wex wac wal ccnv cres wf1o wcel
      wfun f1ocnv f1ofun resfunexg elvd syl wss f1of1 ssv f1ssres sylancl f1eq1
      3syl spcedv alrimiv dfac15 sylibr dfac16 wi wceq breq2 breq1 spcgv alimdv
      orbi12d sylsyld biimtrid mpd wb brdomg mpbid ) ABCOPZCBOPZUBZBCDQRDUCZCBE
      QREUCZUBAUDWCALQZSMQZRZMUCZLUEUDAWILAWHWFSFUFZWFUGZRZMTWKASTFUHZWKTUIZIWM
      TSWJUHZWJUJZWNSTFUKZTSWJULWPWNLWJWFTUMUNVBUOAWMWOWLIWQWOTSWJRWFTUPWLTSWJU
      QWFURTSWFWJUSUTVBWFSWGWKVAVCVDLMVEVFUDNQZUAQZOPZWSWROPZUBZUAUEZNUEZAWCNUA
      VGABGUIZXDWRCOPZCWROPZUBZNUEWCJAXCXHNACHUIZXCXHVHKXBXHUACHWSCVIWTXFXAXGWS
      CWROVJWSCWROVKVNVLUOVMXHWCNBGWRBVIXFWAXGWBWRBCOVKWRBCOVJVNVLVOVPVQAWAWDWB
      WEAXIWAWDVRKBCHDVSUOAXEWBWEVRJCBGEVSUOVNVT $.
    $( $j usage 'onprcf1of1orbd' avoids 'ax-reg' 'ax-inf' 'ax-inf2' 'ax-ac'
       'ax-ac2'; $)
  $}

  ${
    $d A f x $.  $d B f x $.  $d F f x $.
    onprcf1of1ord.1 $e |- ( ph -> F : On -1-1-onto-> _V ) $.
    onprcf1of1ord.2 $e |- ( ph -> ( -. A e. _V -> H : On -1-1-onto-> A ) ) $.
    onprcf1of1ord.3 $e |- ( ph -> ( -. B e. _V -> I : On -1-1-onto-> B ) ) $.
    onprcf1of1ord.4 $e |- J = if ( A e. _V , if (
        B e. _V , K , ( I o. ( `' F |` A ) ) ) , ( H o. ( `' F |` B ) ) ) $.
    onprcf1of1ord.5 $e |- K = ( F ` |^|
        { x e. On | ( ( F ` x ) : A -1-1-> B \/ ( F ` x ) : B -1-1-> A ) } ) $.
    $( If ` F ` is a bijection from the ordinals to the universe, ` H ` is a
       bijection from the ordinals to ` A ` if ` A ` is a proper class, and
       ` I ` is a bijection from the ordinals to ` B ` if ` B ` is a proper
       class, then ` J ` either maps ` A ` one-to-one into ` B ` or maps ` B `
       one-to-one into ` A ` .  This is the ZFC version of (5 ` -> ` 10) in
       ~ https://tinyurl.com/hamkins-gblac .  Note that in NBG set theory the
       first three hypotheses would be replaced by something like
       ` ( ph -> A. X ( -. X e. _V -> E. F F : On -1-1-onto-> X ) ) ` .
       However, we cannot quantify over classes, so we split this into the case
       where ` X ` is the universe, the case where ` X ` is an arbitrary proper
       class ` A ` , and the case where ` X ` is an arbitrary proper class
       ` B ` , which together are sufficient for this proof.  (Contributed by
       BTernaryTau, 17-Sep-2026.) $)
    onprcf1of1ord $p |- ( ph -> ( J : A -1-1-> B \/ J : B -1-1-> A ) ) $=
      ( vf cvv wf1 con0 wb wceq wcel wo wa cfv crab cint wrex wex wf1o ad2antrr
      cv simplr simpr onprcf1of1orbd sylibr crn dff1o5 simprbi syl rexeqdv rexv
      19.43 bitrdi wfn f1ofn f1eq1 orbi12d rexrn 3syl bitr3d mpbid nfrab1 nfint
      nfcv nffv nff1 nfor fveq2 onminsb ccnv cres ccom cif iftrue eqtrid adantl
      ad2antlr eqtrd eqtrdi mpbird eqid onprcf1of1orad iffalse pm2.61dan adantr
      wn wi orcd olcd ) ACPUAZCDHQZDCHQZUBZAWTUCZDPUAZXCXDXEUCZXCCDCDBUKZEUDZQZ
      DCXHQZUBZBRUEZUFZEUDZQZDCXNQZUBZXFXKBRUGZXQXFCDOUKZQZDCXSQZUBZOUHZXRXFXTO
      UHYAOUHUBYCXFCDOOEPPARPEUIZWTXEJUJAWTXEULXDXEUMUNXTYAOVBUOAYCXRSWTXEAYBOE
      UPZUGZYCXRAYFYBOPUGYCAYBOYEPAYDYEPTZJYDRPEQYGRPEUQURUSUTYBOVAVCAYDERVDYFX
      RSJRPEVEYBXKOBREXSXHTXTXIYAXJCDXSXHVFDCXSXHVFVGVHVIVJUJVKXKXQBXOXPBBCDXNB
      XMEBEVNBXLXKBRVLVMVOZBCVNZBDVNZVPBDCXNYHYJYIVPVQXGXMTZXIXOXJXPYKXHXNTZXIX
      OSXGXMEVRZCDXHXNVFUSYKYLXJXPSYMDCXHXNVFUSVGVSUSXFXAXOXBXPXFHXNTZXAXOSXFHI
      XNXFHXEIGEVTZCWAWBZWCZIWTHYQTZAXEWTHWTYQFYODWAWBZWCZYQMWTYQYSWDWEZWGXEYQI
      TXDXEIYPWDWFWHNWIZCDHXNVFUSXFYNXBXPSUUBDCHXNVFUSVGWJXDXEWPZUCZXAXBUUDXACD
      YPQZUUDCDEGYPAYDWTUUCJUJAUUCRDGUIWQWTUUCLUJXDUUCUMYPWKWLUUDHYPTXAUUESUUDH
      YQYPWTYRAUUCUUAWGUUCYQYPTXDXEIYPWMWFWHCDHYPVFUSWJWRWNAWTWPZUCZXBXAUUGXBDC
      YSQZUUGDCEFYSAYDUUFJWOAUUFRCFUIWQUUFKWOAUUFUMYSWKWLUUFXBUUHSZAUUFHYSTUUIU
      UFHYTYSMWTYQYSWMWEDCHYSVFUSWFWJWSWN $.
    $( $j usage 'onprcf1of1ord' avoids 'ax-reg' 'ax-inf' 'ax-inf2' 'ax-ac'
       'ax-ac2'; $)
  $}

  $( If ` F ` maps ` A ` one-to-one into the ordinals or ` H ` maps the
     ordinals one-to-one into ` A ` , then either ` A ` can be mapped
     one-to-one into the ordinals (by ` F ` ), or the ordinals can be mapped
     one-to-one into ` A ` (by ` H ` ).  This is the ZFC version of (10 ` -> `
     9) in ~ https://tinyurl.com/hamkins-gblac .  Note that in NBG set theory
     the antecedent would be something like
     ` A. A A. X ( E. F F : A -1-1-> X \/ E. H H : X -1-1-> A ) ` , but since
     we cannot quantify over classes, we instead consider only the case
     ` X = On ` which is sufficient for this proof.  The proof is trivial but
     is included for completeness.  (Contributed by BTernaryTau,
     17-Sep-2026.) $)
  f1oronf1or $p |- ( ( F : A -1-1-> On \/ H : On -1-1-> A ) ->
      ( F : A -1-1-> On \/ H : On -1-1-> A ) ) $=
    ( con0 wf1 wo id ) ADBEDACEFG $.
  $( $j usage 'f1oronf1or' avoids 'ax-ac' 'ax-ac2'; $)


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Real and complex numbers
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  $( Integer ordering relation.  (Contributed by BTernaryTau, 24-Sep-2023.) $)
  zltp1ne $p |- ( ( A e. ZZ /\ B e. ZZ ) ->
        ( ( A + 1 ) < B <-> ( A < B /\ B =/= ( A + 1 ) ) ) ) $=
    ( cz wcel wa c1 caddc co clt wbr cle wne cr zre peano2re ltlen sylan syl2an
    wb zltp1le anbi1d bitr4d ) ACDZBCDZEZAFGHZBIJZUFBKJZBUFLZEZABIJZUIEUCAMDZBM
    DZUGUJSZUDANBNULUFMDUMUNAOUFBPQRUEUKUHUIABTUAUB $.

  $( Positive integer ordering relation.  (Contributed by BTernaryTau,
     24-Sep-2023.) $)
  nnltp1ne $p |- ( ( A e. NN /\ B e. NN ) ->
        ( ( A + 1 ) < B <-> ( A < B /\ B =/= ( A + 1 ) ) ) ) $=
    ( cn wcel cz c1 caddc co clt wbr wne wa wb nnz zltp1ne syl2an ) ACDAEDBEDAF
    GHZBIJABIJBQKLMBCDANBNABOP $.

  $( Nonnegative integer ordering relation.  (Contributed by BTernaryTau,
     24-Sep-2023.) $)
  nn0ltp1ne $p |- ( ( A e. NN0 /\ B e. NN0 ) ->
        ( ( A + 1 ) < B <-> ( A < B /\ B =/= ( A + 1 ) ) ) ) $=
    ( cn0 wcel cz c1 caddc co clt wbr wne wa wb nn0z zltp1ne syl2an ) ACDAEDBED
    AFGHZBIJABIJBQKLMBCDANBNABOP $.


  $( A finite set is equal to its subset if they are the same size.
     (Contributed by BTernaryTau, 3-Oct-2023.) $)
  fisshasheq $p |- ( ( B e. Fin /\ A C_ B /\ ( # ` A ) = ( # ` B ) ) ->
        A = B ) $=
    ( cfn wcel wss chash cfv wceq w3a ssfi 3adant3 wi wa cen wbr hashen biimp3a
    pm3.2 3ad2ant2 expcom fisseneq 3expa sylsyld 3expb com23 3impia 3com23 mpd
    ) BCDZABEZAFGBFGHZIACDZABHZUIUJULUKBAJKUIUKUJULUMLZUIUKUJUNUIUKMZULUJUMULUO
    UJUMLZULUIUKUPULUIUKIABNOZUJUIUJMZUMULUIUKUQABPQUIULUJURLUKUIUJRSURUQUMUIUJ
    UQUMABUAUBTUCUDTUEUFUGUH $.


  ${
    $d A a $.
    $( The Fundamental Theorem of Enumeration.  According to Doron Zeilberger
       (in
~ https://sites.math.rutgers.edu/~~zeilberg/mamarim/mamarimPDF/enu.pdf ), this
       theorem was independently discovered by several anonymous cave-dwellers.

       Zeilberger also states that "While this formula is still useful after
       all these years, enumerating specific finite sets is no longer
       considered mathematics.  A genuine mathematical fact has to incorporate
       infinitely many facts".  Fortunately, theorems in Metamath are actually
       theorem schemes that correspond to an infinite number of object-language
       theorems, so this concern does not apply to us.

       See ~ 1enumen for a version that uses equinumerosity , ~ 1enumcard for a
       version that uses the ` card ` function, and ~ 1enumkard for a version
       that uses the ` kard ` function.

       (Contributed by BTernaryTau, 26-Jun-2026.) $)
    1enum $p |- ( A e. Fin -> ( # ` A ) = sum_ a e. A 1 ) $=
      ( cfn wcel c1 csu chash cfv fsumconst1 eqcomd ) ACDAEBFAGHABIJ $.
  $}


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Graph theory
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)


  ${
    $d A e a b $.  $d B e a b $.  $d e E a b $.  $d e G a b $.  $d e V a b $.
    cplgredgex.1 $e |- V = ( Vtx ` G ) $.
    cplgredgex.2 $e |- E = ( Edg ` G ) $.
    $( Any two (distinct) vertices in a complete graph are connected to each
       other by at least one edge.  (Contributed by BTernaryTau,
       2-Oct-2023.) $)
    cplgredgex $p |- ( G e. ComplGraph -> ( ( A e. V /\ B e. ( V \ { A } ) ) ->
              E. e e. E { A , B } C_ e ) ) $=
      ( va vb ccplgr wcel csn cdif cpr cv wss wrex wa wi simp2 simp3 wceq eleq1
      w3a sneq difeq2d eleq2d anbi12d preq1 sseq1d rexbidv imbi12d anbi2d preq2
      sylan9bb wral iscplgredg ibi rsp2 syl 3ad2ant1 vtocl2d mp2and 3expib ) EK
      LZAFLZBFAMZNZLZABOZCPZQZCDRZVFVGVJUEZVGVJVNVFVGVJUAZVFVGVJUBZVOIPZFLZJPZF
      VRMZNZLZSZVRVTOZVLQZCDRZTZVGVJSZVNTZIJABFVIVPVQVRAUCZWHVGVTVILZSZAVTOZVLQ
      ZCDRZTVTBUCZWJWKWDWMWGWPWKVSVGWCWLVRAFUDWKWBVIVTWKWAVHFVRAUFUGUHUIWKWFWOC
      DWKWEWNVLVRAVTUJUKULUMWQWMWIWPVNWQWLVJVGVTBVIUDUNWQWOVMCDWQWNVKVLVTBAUOUK
      ULUMUPVFVGWHVJVFWGJWBUQIFUQZWHVFWRICJDEFKGHURUSWGIJFWBUTVAVBVCVDVE $.
  $}

  ${
    $d A e $.  $d B e $.  $d e E $.  $d e G $.  $d e V $.
    cusgredgex.1 $e |- V = ( Vtx ` G ) $.
    cusgredgex.2 $e |- E = ( Edg ` G ) $.
    $( Any two (distinct) vertices in a complete simple graph are connected to
       each other by an edge.  (Contributed by BTernaryTau, 3-Oct-2023.) $)
    cusgredgex $p |- ( G e. ComplUSGraph ->
          ( ( A e. V /\ B e. ( V \ { A } ) ) -> { A , B } e. E ) ) $=
      ( ve wcel wa wceq wex wi syl sylib chash cfv c2 adantl cvv ccusgr csn cpr
      cdif wss wrex ccplgr cusgrcplgr cplgredgex imp df-rex wne eldifsni necomd
      cv hashprg mpbid cusgr cusgrusgr usgredgppr sylan adantr eqtr4d simpl cfn
      cn0 2nn0 hashvnfin mp2an fisshasheq syl3an1 3comr 3exp sylc 3com23 3expia
      vex 3impa imdistand eximdv mpd pm3.22 eqcom anbi1i eximi eleq1 ceqsexv ex
      prex ) DUAIZAEIZBEAUBUDZIZJZABUCZCIZWJWNJZHUOZWOKZWRCIZJZHLZWPWQWTWOWRKZJ
      ZHLZXBWQWTWOWRUEZJZHLZXEWQXFHCUFZXHWJWNXIWJDUGIWNXIMDUHABHCDEFGUINUJXFHCU
      KOWQXGXDHWQWTXFXCWJWNWTXFXCMZWJWTWNXJWJWTWNXJWJWTJZWNJZWOPQZWRPQZKZXKXJXL
      XMRXNWNXMRKZXKWNABULZXPWMXQWKWMBABEAUMUNSABEWLUPUQSXKXNRKZWNWJDURIWTXRDUS
      WRCDGUTVAZVBVCXKWNVDXOXKXFXCXKXFXOXCXKWRVEIZXFXOXCXKXRXTXSWRTIRVFIXRXTMHV
      QVGWRRTVHVINWOWRVJVKVLVMVNVRVOVPVSVTWAXDXAHXDXCWTJXAWTXCWBXCWSWTWOWRWCWDO
      WENWTWPHWOABWIWRWOCWFWGOWH $.
  $}

  ${
    cusgredgex2.1 $e |- V = ( Vtx ` G ) $.
    cusgredgex2.2 $e |- E = ( Edg ` G ) $.
    $( Any two distinct vertices in a complete simple graph are connected to
       each other by an edge.  (Contributed by BTernaryTau, 4-Oct-2023.) $)
    cusgredgex2 $p |- ( G e. ComplUSGraph ->
          ( ( A e. V /\ B e. V /\ A =/= B ) -> { A , B } e. E ) ) $=
      ( wcel wne w3a csn cdif wa ccusgr cpr eldifsn necom anbi2i sylbbr anim2i
      3impb cusgredgex syl5 ) AEHZBEHZABIZJUDBEAKLHZMZDNHABOCHUDUEUFUHUEUFMZUGU
      DUGUEBAIZMUIBEAPUJUFUEBAQRSTUAABCDEFGUBUC $.
  $}


  $( Two words represent a walk if and only if their reverses also represent a
     walk.  (Contributed by BTernaryTau, 4-Dec-2023.) $)
  revwlkb $p |- ( ( F e. Word W /\ P e. Word U ) -> ( F ( Walks ` G ) P <->
    ( reverse ` F ) ( Walks ` G ) ( reverse ` P ) ) ) $=
    ( cword wcel wa cwlks cfv creverse revwlk revrev breqan12d imbitrid impbid2
    wbr ) CEFGZABFGZHZCADIJZQZCKJZAKJZUAQZACDLUEUCKJZUDKJZUAQTUBUDUCDLRSUFCUGAU
    AECMBAMNOP $.


  $( A non-trivial cycle in a simple graph has a length greater than 2.
     (Contributed by BTernaryTau, 24-Sep-2023.) $)
  usgrgt2cycl $p |- ( ( G e. USGraph /\ F ( Cycles ` G ) P /\ F =/= (/) ) ->
    2 < ( # ` F ) ) $=
    ( wcel cfv wbr c0 wne c2 clt c1 cc0 wa cn0 syl adantr cvv wb 3adant3 caddc
    cusgr ccycls w3a chash cr cwlks cycliswlk wlkcl nn0red cle relwlk brrelex1i
    nn0ge0d hasheq0 necon3bid bicomd 3syl biimpa ne0gt0d 3adant1 cumgr usgrumgr
    umgrn1cycl sylan 0nn0 nn0ltp1ne sylancr 0p1e1 breq1i neeq2i anbi2i 3ad2ant2
    co 3bitr3g mpbir2and usgrn2cycl df-2 1nn0 bitrid bitr4di ) CUADZBACUBEFZBGH
    ZUCZIBUDEZJFZKWEJFZWEIHZWDWGLWEJFZWEKHZWBWCWIWAWBWCMWEWBWEUEDWCWBWEWBBACUFE
    ZFZWENDZABCUGZABCUHZOZUIPWBLWEUJFZWCWBWLWQWNWLWEWOUMOPWBWCWELHZWBWLBQDZWCWR
    RWNBAWKCUKULWSWRWCWSWELBGBQUNUOUPUQURUSUTWAWBWJWCWACVADWBWJCVBABCVCVDSWBWAW
    GWIWJMZRWCWBLKTVMZWEJFZWIWEXAHZMZWGWTWBLNDWMXBXDRVEWPLWEVFVGXAKWEJVHVIXCWJW
    IXAKWEVHVJVKVNVLVOWAWBWHWCABCVPSWDWFWGWEKKTVMZHZMZWGWHMWBWAWFXGRWCWFXEWEJFZ
    WBXGIXEWEJVQVIWBKNDWMXHXGRVRWPKWEVFVGVSVLWHXFWGIXEWEVQVJVKVTVO $.

  ${
    usgrcyclgt2v.1 $e |- V = ( Vtx ` G ) $.
    $( A simple graph with a non-trivial cycle must have at least 3 vertices.
       (Contributed by BTernaryTau, 5-Oct-2023.) $)
    usgrcyclgt2v $p |- ( ( G e. USGraph /\ F ( Cycles ` G ) P /\ F =/= (/) ) ->
              2 < ( # ` V ) ) $=
      ( cusgr wcel ccycls cfv wbr c0 wne c2 chash cxr a1i cxnn0 xnn0xr 3ad2ant2
      cvv w3a 2re rexri cwlks cn0 cycliswlk wlkcl 4syl cvtx fvexi hashxnn0 mp2b
      nn0xnn0 usgrgt2cycl cle cpths cyclispth pthhashvtx syl xrltletrd ) CFGZBA
      CHIJZBKLZUAZMBNIZDNIZMOGVDMUBUCPVBVAVEOGZVCVBBACUDIJVEUEGVEQGVGABCUFABCUG
      VEUMVERUHSVFOGZVDDTGVFQGVHDCUIEUJDTUKVFRULPABCUNVBVAVEVFUOJZVCVBBACUPIJVI
      ABCUQABCDEURUSSUT $.
  $}


  ${
    $d V a b c $.  $d f G p a b c $.
    cusgr3cyclex.1 $e |- V = ( Vtx ` G ) $.
    $( Every complete simple graph with more than two vertices has a 3-cycle.
       (Contributed by BTernaryTau, 4-Oct-2023.) $)
    cusgr3cyclex $p |- ( ( G e. ComplUSGraph /\ 2 < ( # ` V ) ) ->
          E. f E. p ( f ( Cycles ` G ) p /\ ( # ` f ) = 3 ) ) $=
      ( va vb vc wcel cv wne w3a wrex cfv wa wex wi cpr df-3an cusgredgex2 wceq
      ccusgr ccycls wbr chash c3 c2 clt 3anass bianass cumgr cusgrusgr usgrumgr
      cedg cusgr syl 3simpc ancli biimpi an32 anbi1i anass sylbb anasss anandi3
      syl2an eqid biimtrrid anim12d syl5 3anan32 eleq1i 3anbi3i bitr3i imbitrdi
      an4 prcom pm5.3 sylib cc0 umgr3cyclex 3simpa 2eximi 3expib sylsyld sylbir
      expdimp reximdvva reximdva rexlimivw syl6 cvv cvtx fvexi hashgt23el impel
      id mpan ) BUBIZFJZGJZKZWTHJZKZXAXCKZLZHCMGCMZFCMZAJZDJZBUCNUDZXIUENUFUAZO
      ZDPAPZUGCUENUHUDZWSXHXNHCMZGCMZFCMXNWSXGXQFCWSWTCIZOZXFXNGHCCXSXACIZXCCIZ
      OZOWSXRXTYALZOXFXNQYCXRYBWSXRXTYAUIUJWSYCXFXNWSBUKIZYCXFOZYCWTXARBUNNZIZX
      AXCRYFIZXCWTRZYFIZLZOZXNWSBUOIYDBULBUMUPWSYEYKQYEYLQWSYEYGWTXCRZYFIZOZYHO
      ZYKYEYCXBXDOZOZYBXEOZOZWSYPYCYCYBOZYQXEOZYTXFYCYBXRXTYAUQURXFUUBXBXDXESUS
      UUAYQXEYTUUAYQOZXEOYRYBOZXEOYTUUCUUDXEYCYBYQUTVAYRYBXEVBVCVDVFWSYRYOYSYHY
      RXRXTOZXBOZXRYAOZXDOZOZWSYOYRUUEUUGOZYQOUUIYCUUJYQXRXTYAVEVAUUEUUGXBXDVPV
      CWSUUFYGUUHYNUUFXRXTXBLWSYGXRXTXBSWTXAYFBCEYFVGZTVHUUHXRYAXDLWSYNXRYAXDSW
      TXCYFBCEUUKTVHVIVJYSXTYAXELWSYHXTYAXESXAXCYFBCEUUKTVHVIVJYPYGYHYNLYKYGYHY
      NVKYNYJYGYHYMYIYFWTXCVQVLVMVNVOYCXFYKVRVSYDYCYKXNYDYCYKLXKXLVTXJNWTUAZLZD
      PAPXNWTXAXCAYFBCDEUUKWAUUMXMADXKXLUULWBWCUPWDWEWGWFWHWIXQXNFCXPXNGCXNXNHC
      XNWQWJWJWJWKCWLIXOXHCBWMEWNCWLFGHWOWRWP $.
  $}


  ${
    2cycl2d.1 $e |- P = <" A B A "> $.
    2cycl2d.2 $e |- F = <" J K "> $.
    2cycl2d.3 $e |- ( ph -> ( A e. V /\ B e. V ) ) $.
    2cycl2d.4 $e |- ( ph -> A =/= B ) $.
    2cycl2d.5 $e |- ( ph ->
          ( { A , B } C_ ( I ` J ) /\ { A , B } C_ ( I ` K ) ) ) $.
    2cycl2d.6 $e |- V = ( Vtx ` G ) $.
    2cycl2d.7 $e |- I = ( iEdg ` G ) $.
    2cycl2d.8 $e |- ( ph -> J =/= K ) $.
    $( Construction of a 2-cycle from two given edges in a graph.  (Contributed
       by BTernaryTau, 16-Oct-2023.) $)
    2cycl2d $p |- ( ph -> F ( Cycles ` G ) P ) $=
      ( wa wss wcel w3a simpl jccir df-3an sylibr wne necomd jca cpr cfv sseq1i
      prcom anbi2i sylib eqidd 2cycld ) ABCBDEFGHIJKLABJUAZCJUAZSZURSURUSURUBAU
      TURMURUSUCUDURUSURUEUFABCUGCBUGNABCNUHUIABCUJZHGUKTZVAIGUKZTZSVBCBUJZVCTZ
      SOVDVFVBVAVEVCBCUMULUNUOPQRABUPUQ $.
  $}


$(
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
  Acyclic graphs
-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-.-
$)

  ${
    $d f g p $.  $d f G p $.  $d f V p $.
    acycgr0v.1 $e |- V = ( Vtx ` G ) $.
    $( A null graph (with no vertices) is an acyclic graph.  (Contributed by
       BTernaryTau, 11-Oct-2023.) $)
    acycgr0v $p |- ( ( G e. W /\ V = (/) ) -> G e. AcyclicGraph ) $=
      ( vf vp vg c0 wceq wcel cv ccycls cfv wbr wne wa wex wn df-br nexdv cwlks
      cacycgr br0 wss cpths cc0 chash cvv df-cycls relmptopab cycliswlk 3imtr3i
      wb cop relssi cvtx eqeq1i g0wlk0 sylbi sseqtrid breq notbid 3syl intnanrd
      ss0 mpbiri isacycgr biimpar sylan2 ) BHIZACJZEKZFKZALMZNZVLHOZPZFQZEQRZAU
      BJZVJVREVJVQFVJVOVPVJVORZVLVMHNZRZVLVMUCVJVNHUDVNHIZWAWCUMVJAUAMZVNHEFVNW
      EVLVMGKUEMNUFVMMVLUGMVMMIPGEFUHALEGFUIUJVOVLVMWENVLVMUNZVNJWFWEJVMVLAUKVL
      VMVNSVLVMWESULUOVJAUPMZHIWEHIBWGHDUQAURUSUTVNVEWDVOWBVLVMVNHVAVBVCVFVDTTV
      KVTVSEACFVGVHVI $.
  $}

  ${
    $d f G p $.  $d f V p $.
    acycgrv.1 $e |- V = ( Vtx ` G ) $.
    $( A simple graph with two vertices is an acyclic graph.  (Contributed by
       BTernaryTau, 12-Oct-2023.) $)
    acycgr2v $p |- ( ( G e. USGraph /\ ( # ` V ) = 2 ) ->
              G e. AcyclicGraph ) $=
      ( vf vp cusgr wcel chash cfv c2 wceq wa cv wbr wne wex wn cxr cvv nexdv
      cacycgr ccycls w3a clt usgrcyclgt2v 2re rexri fvexi hashxrcl ax-mp xrltne
      c0 cvtx mp3an12 neneqd syl 3expib con2d imp wb isacycgr adantr mpbird ) A
      FGZBHIZJKZLZAUAGZDMZEMZAUBINZVIULOZLZEPZDPQZVGVNDVGVMEVDVFVMQVDVMVFVDVKVL
      VFQZVDVKVLUCJVEUDNZVPVJVIABCUEVQVEJJRGVERGZVQVEJOJUFUGBSGVRBAUMCUHBSUIUJJ
      VEUKUNUOUPUQURUSTTVDVHVOUTVFDAFEVAVBVC $.
  $}

  ${
    $d f g p $.  $d f G p $.  $d f V p $.
    prclisacycgr.1 $e |- V = ( Vtx ` G ) $.
    $( A proper class (representing a null graph, see ~ vtxvalprc ) has the
       property of an acyclic graph (see also ~ acycgr0v ).  (Contributed by
       BTernaryTau, 11-Oct-2023.)  (New usage is discouraged.) $)
    prclisacycgr $p |- ( -. G e. _V ->
              -. E. f E. p ( f ( Cycles ` G ) p /\ f =/= (/) ) ) $=
      ( vg cvv wcel wn c0 wceq cv ccycls cfv wbr wa wex cvtx df-br nexdv eqtrid
      wne fvprc br0 wss cwlks cpths cc0 chash df-cycls relmptopab cop cycliswlk
      3imtr3i relssi eqeq1i g0wlk0 sylbi sseqtrid ss0 breq notbid 3syl intnanrd
      wb mpbiri syl ) BGHIZCJKZALZDLZBMNZOZVJJUBZPZDQZAQIVHCBRNZJEBRUCUAVIVPAVI
      VODVIVMVNVIVMIZVJVKJOZIZVJVKUDVIVLJUEVLJKZVRVTVEVIBUFNZVLJADVLWBVJVKFLUGN
      OUHVKNVJUINVKNKPFADGBMAFDUJUKVMVJVKWBOVJVKULZVLHWCWBHVKVJBUMVJVKVLSVJVKWB
      SUNUOVIVQJKWBJKCVQJEUPBUQURUSVLUTWAVMVSVJVKVLJVAVBVCVFVDTTVG $.
  $}

  ${
    $d f G p $.  $d f V p $.
    cusgracyclt3v.1 $e |- V = ( Vtx ` G ) $.
    $( A complete simple graph is acyclic if and only if it has fewer than
       three vertices.  (Contributed by BTernaryTau, 20-Oct-2023.) $)
    cusgracyclt3v $p |- ( G e. ComplUSGraph ->
              ( G e. AcyclicGraph <-> ( # ` V ) < 3 ) ) $=
      ( vf vp ccusgr wcel chash cfv c3 clt wbr c0 wne wa wex wb cvv wceq cc0 cv
      cacycgr ccycls wn isacycgr c2 cle c1 cmin co cn0 cxnn0 3nn0 cvtx hashxnn0
      fvexi ax-mp xnn0lem1lt mp2an cxr rexri xnn0xr xrlenlt breq1i cusgr3cyclex
      3re 3m1e2 3bitr3i 3ne0 neeq1 mpbiri hasheq0 necon3bii sylib anim2i 2eximi
      ex biimtrid con1d sylbid cusgr wi cusgrusgr usgrcyclgt2v 3expib imbitrrdi
      elv syl exlimdvv con2d sylibrd impbid ) AFGZAUBGZBHIZJKLZWMWNDUAZEUAZAUCI
      LZWQMNZOZEPDPZUDZWPDAFEUEZWMWPXBWPUDZUFWOKLZWMXBJWOUGLZJUHUIUJZWOKLZXEXFJ
      UKGWOULGZXGXIQUMBRGXJBAUNCUPBRUOUQZJWOURUSJUTGWOUTGZXGXEQJVFVAXJXLXKWOVBU
      QJWOVCUSXHUFWOKVGVDVHZWMXFXBWMXFOWSWQHIZJSZOZEPDPXBDABECVEXPXADEXOWTWSXOX
      NTNZWTXOXQJTNVIXNJTVJVKXNTWQMXNTSWQMSQDWQRVLWGVMVNVOVPWHVQVRVSVTWMWPXCWNW
      MXBWPWMXAXEDEWMXAXFXEWMAWAGZXAXFWBAWCXRWSWTXFWRWQABCWDWEWHXMWFWIWJXDWKWL
      $.
  $}


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Model theory
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  $c |=. $.  $( Standard model predicate $)
  $c Ax-Ext $.  $( Axiom of Extensionality $)
  $c Ax-Rep* $.  $( Strong Axiom Scheme of Replacement $)

  $( Extend wff notation to include a predicate for standard models of the
     Axiom of Extensionality. $)
  wsmext $a wff M |=. Ax-Ext $.

  $( Extend wff notation to include a predicate for standard models of a strong
     version of the Axiom Scheme of Replacement. $)
  wsmrep $a wff M |=. Ax-Rep* $.

  ${
    $d M x y z $.
    $( Define the standard model of Extensionality predicate, which is true for
       a class that is a model of the Axiom of Extensionality under the
       membership predicate.  Our notation is similar to that of ~ df-prv and
       ~ df-gzext ( ` M |= AxExt ` ), but ` M |=. Ax-Ext ` uses a different
       double turnstile character and a different format for the axiom name.
       (Contributed by BTernaryTau, 2-Oct-2026.) $)
    df-smext $a |- ( M |=. Ax-Ext <->
        A. x e. M A. y e. M ( A. z e. M ( z e. x <-> z e. y ) -> x = y ) ) $.
  $}

  ${
    $d M f w x y z $.
    $( Define the strong Axiom Scheme of Replacement predicate, which is true
       for a class that is a standard model of the strong version of the Axiom
       Scheme of Replacement used in ~ wfaxrep (see comments there).  Our
       notation includes an asterisk because we cannot guarantee that a
       standard model of the Axiom Scheme of Replacement will also be a
       standard model of this strong version.  However, proving that a class is
       a standard model of the strong Axiom Scheme of Replacement is sufficient
       to prove that it is also a standard model of the ZF Axiom Scheme of
       Replacement.

       The exact expression used in ~ wfaxrep is unsuitable for use in a
       definition because it contains a wff metavariable that we cannot
       quantify over.  Instead, this definition uses the specific instance
       where ` ph ` is replaced with
       ` ( Fun f /\ w e. dom f /\ ( f `` w ) = z ) ` .  This allows the set
       ` f ` to effectively take on the role of the function-like wff, and
       since ` f ` is a setvar, we are free to add a universal quantifier over
       it.  The full scheme can then be recovered from this definition using
       ~ smrepsrep .

       This approach works because we can use our ~ ax-rep to guarantee the
       existence of a suitable ` f ` in ` _V ` for any ` x ` and function-like
       ` ph ` .  Note that ` M ` is not guaranteed to contain a suitable ` f `
       (since it might not model the necessary axioms), so we must use an
       unrestricted universal quantifier for ` f ` .

       (Contributed by BTernaryTau, 30-Sep-2026.) $)
    df-smrep $a |- ( M |=. Ax-Rep* <-> A. f A. x e. M ( A. w e. M E. y e. M
        A. z e. M ( A. y ( Fun f /\ w e. dom f /\ ( f ` w ) = z ) -> z = y ) ->
        E. y e. M A. z e. M ( z e. y <-> E. w e. M ( w e. x /\
        A. y ( Fun f /\ w e. dom f /\ ( f ` w ) = z ) ) ) ) ) $.
  $}

  ${
    $d x y $.  $d M w y z $.
    srepdflem1.1 $e |- F/ w ph $.
    srepdflem1.2 $e |- ( ph ->
        A. w e. M E. y e. M A. z e. M ( A. y ps -> z = y ) ) $.
    srepdflem1.3 $e |- F = ( G |` x ) $.
    srepdflem1.4 $e |- G = { <. w , z >. | ( w e. M /\ z e. M /\ A. y ps ) } $.
    $( Lemma for ~ srepdf .  (Contributed by BTernaryTau, 30-Sep-2026.) $)
    srepdflem1 $p |- ( ( ph /\ z e. M ) ->
        ( E. w e. M ( w e. x /\ A. y ps ) <-> E. w e. M
        ( w e. x /\ A. y ( Fun F /\ w e. dom F /\ ( F ` w ) = z ) ) ) ) $=
      ( cv wcel wa wal wfun w3a wral wel cdm cfv wceq nfv 3anass baibr wi simp2
      nfan a1i ibar nfa1 weq wrex wex rexex ralimi syl cres copab reseq1i eqtri
      fwfffunres wrmo rmo2i funopab funeqi 2reu5lem2 3bitr4i sylibr funres 3syl
      3biant1d bitrd sylan9bbr nf3an nfopab nfcxfr nfcv nfres nffun nfcri nfeq1
      wmo nfdm nffv 19.3 bitr4di biimpd jcad biimprd adantld impbid rexbida ) A
      ENZIOZPZFCUAZBDQZPZWSGRZFNZGUBZOZXCGUCZWPUDZSZDQZPZFIAWQFJWQFUEUJXCIOZXAX
      KWSWTSZWRXJXLXKXAXKWSWTUFUGWRXLXJWRXLWSXIXLWSUHWRXKWSWTUIUKWRXLXIWRXLXHXI
      WQXLWQXLPZAXHWQXLULAXMXEXGPXHAWTCDEFIGBDUMZAWTEDUNUHEITZDIUOZFITZXODUPZFI
      TKXPXRFIXODIUQURUSGHCNZUTZXKWQWTSZFEVAZXSUTLHYBXSMVBVCVDAXGXEXBAXTRZXBAXQ
      HRZYCKXQWTEIVEZFITZYDXPYEFIWTEDIXNVFURYBRYAEWEFQYDYFYAFEVGHYBMVHWTFEIIVIV
      JVKXSHVLVMGXTLVHVKVNVOVPXHDXBXEXGDDGDGXTLDHXSDHYBMYAFEDXKWQWTDXKDUEWQDUEX
      NVQVRVSDXSVTWAVSZWBDFXDDGYGWFWCDXFWPDXCGYGDXCVTWGWDVQWHWIZWJWKWRXIXLWSWRX
      LXIYHWLWMWNVPWO $.
  $}

  ${
    $d F f $.  $d f w x y z $.  $d M f w y z $.
    srepdflem2.1 $e |- F/ f ph $.
    srepdflem2.2 $e |- F/ w ph $.
    srepdflem2.3 $e |- F/ y ph $.
    srepdflem2.4 $e |- F/ z ph $.
    srepdflem2.5 $e |- ( ph -> x e. M ) $.
    srepdflem2.6 $e |- ( ph -> ( A. w e. M E. y e. M A. z e. M (
        A. y ( Fun f /\ w e. dom f /\ ( f ` w ) = z ) -> z = y ) ->
        E. y e. M A. z e. M ( z e. y <-> E. w e. M ( w e. x /\
        A. y ( Fun f /\ w e. dom f /\ ( f ` w ) = z ) ) ) ) ) $.
    srepdflem2.7 $e |- ( ph ->
        A. w e. M E. y e. M A. z e. M ( A. y ps -> z = y ) ) $.
    srepdflem2.8 $e |- F = ( G |` x ) $.
    srepdflem2.9 $e |- G = { <. w , z >. | ( w e. M /\ z e. M /\ A. y ps ) } $.
    $( Lemma for ~ srepdf .  (Contributed by BTernaryTau, 30-Sep-2026.) $)
    srepdflem2 $p |- ( ph ->
        E. y e. M A. z e. M ( z e. y <-> E. w e. M ( w e. x /\ A. y ps ) ) ) $=
      ( wcel cv wfun cdm cfv wceq w3a wal wa wrex wb wral cvv cres wi wrmo nfa1
      weq rmo2i ralimi copab wmo funopab funeqi 2reu5lem2 sylibr resfunexg elvd
      3bitr4i 3syl eqeltrid wex elex2 rmoeq simp3 eqcomd spsv rmoimi ax-mp rmo6
      mpbi adantr ralrimia mpd alrimi nfv nf3an nfopab nfcv nfres nfeq2 nfopab2
      nfcxfr nfopab1 funeq dmeq eleq2d fveq1 eqeq1d anbi2d rexbid bibi2d ralbid
      3anbi123d albid spcgv sylc srepdflem1 biantr sylan2 ralimdaa a1d reximdai
      expcom ) AEUAZDUAZTZFUAZCUAZTZHUBZXQHUCZTZXQHUDZXNUEZUFZDUGZUHZFJUIZUJZEJ
      UKZDJUIZXPXSBDUGZUHFJUIZUJZEJUKZDJUIAHULTXPXSGUAZUBZXQYPUCZTZXQYPUDZXNUEZ
      UFZDUGZUHZFJUIZUJZEJUKZDJUIZGUGYKAHIXRUMZULRAYLEDUQZUNEJUKDJUIZFJUKZIUBZU
      UIULTZQUULYLEJUOZFJUKZUUMUUKUUOFJYLEDJBDUPZURUSXQJTZXNJTZYLUFZFEUTZUBUUTE
      VAFUGUUMUUPUUTFEVBIUVASVCYLFEJJVDVHVEUUMUUNCIXRULVFVGVIVJAUUHGKAUUCUUJUNE
      JUKDJUIZFJUKUUHAUVBFJLAUVBUURAXRJTXOJTZDVKZUVBODXRJVLUUCEJUOZUVDUVBUNXNYT
      UEZEJUOUVEEYTJVMUUCUVFEJUUBUVFDUUBYTXNYQYSUUAVNVOVPVQVRUUCEDDJUUBDUPVSVTV
      IWAWBPWCWDUUHYKGHULYPHUEZUUGYJDJDYPHDHUUIRDIXRDIUVASUUTFEDUURUUSYLDUURDWE
      UUSDWEUUQWFWGWLDXRWHWIWLWJZUVGUUFYIEJEYPHEHUUIREIXREIUVASUUTFEWKWLEXRWHWI
      WLWJUVGUUEYHXPUVGUUDYGFJFYPHFHUUIRFIXRFIUVASUUTFEWMWLFXRWHWIWLWJUVGUUCYFX
      SUVGUUBYEDUVHUVGYQXTYSYBUUAYDYPHWNUVGYRYAXQYPHWOWPUVGYTYCXNXQYPHWQWRXCXDW
      SWTXAXBWTXEXFAYJYODJMAYJYOUNUVCAYIYNEJNYIAUUSUHZYNUVIYIYMYHUJYNABCDEFHIJL
      QRSXGXPYHYMXHXIXMXJXKXLWC $.
  $}

  ${
    $d ph g $.  $d ps g $.  $d f g w x y z $.  $d M f g w y z $.
    srepdf.1 $e |- F/ f ph $.
    srepdf.2 $e |- F/ w ph $.
    srepdf.3 $e |- F/ x ph $.
    srepdf.4 $e |- F/ y ph $.
    srepdf.5 $e |- F/ z ph $.
    srepdf.6 $e |- ( ph -> A. x e. M ( A. w e. M E. y e. M A. z e. M (
        A. y ( Fun f /\ w e. dom f /\ ( f ` w ) = z ) -> z = y ) ->
        E. y e. M A. z e. M ( z e. y <-> E. w e. M ( w e. x /\
        A. y ( Fun f /\ w e. dom f /\ ( f ` w ) = z ) ) ) ) ) $.
    $( Derive the strong version of the Axiom Scheme of Replacement used in
       ~ wfaxrep (see comments there) from a particular instance of that
       version of Replacement.  Note that this theorem depends on ~ ax-rep , so
       it does not follow that we could replace ~ ax-rep with an axiom that
       lacks a wff metavariable.  (Contributed by BTernaryTau, 30-Sep-2026.) $)
    srepdf $p |- ( ph -> A. x e. M ( A. w e. M E. y e. M A. z e. M (
        A. y ps -> z = y ) -> E. y e. M A. z e. M ( z e. y <->
        E. w e. M ( w e. x /\ A. y ps ) ) ) ) $=
      ( vg wal wi wral wrex nfan weq wel wa wb cv wcel ax-5 w3a copab cres nfa1
      nfv nfra1 nfal nfcv nfre1 nfralw nfrexw simplr wfun cdm wceq alrimi funeq
      cfv eleq2d fveq1 eqeq1d 3anbi123d albidv imbi1d rexralbidv ralbidv anbi2d
      dmeq rexbidv bibi2d imbi12d cbvalvw sylib 19.21bi adantr simpr srepdflem2
      r19.21bi eqid ex syl5 ralrimia ) ABDPZEDUAZQZEHRZDHSZFHRZEDUBZFCUBZWJUCFH
      SUDEHRDHSZQCHKWOWOOPZACUEZHUFZUCZWRWOOUGXBWSWRXBWSUCZBCDEFOFUEZHUFEUEZHUF
      WJUHFEUIZWTUJZXFHXBWSOXBOULWOOUKTXBWSFAXAFJXAFULTWOFOWNFHUMUNTXBWSDAXADLX
      ADULTWODOWNDFHDHUOWMDHUPUQUNTXBWSEAXAEMXAEULTWOEOWNEFHEHUOZWMEDHXHWLEHUMU
      RUQUNTAXAWSUSXBOUEZUTZXDXIVAZUFZXDXIVEZXEVBZUHZDPZWKQZEHRDHSZFHRZWPWQXPUC
      ZFHSZUDZEHRDHSZQZWSAYDCHAYDCHRZOAGUEZUTZXDYFVAZUFZXDYFVEZXEVBZUHZDPZWKQZE
      HRDHSZFHRZWPWQYMUCZFHSZUDZEHRDHSZQZCHRZGPYEOPAUUBGINVCUUBYEGOGOUAZUUAYDCH
      UUCYPXSYTYCUUCYOXRFHUUCYNXQDEHHUUCYMXPWKUUCYLXODUUCYGXJYIXLYKXNYFXIVDUUCY
      HXKXDYFXIVOVFUUCYJXMXEXDYFXIVGVHVIVJZVKVLVMUUCYSYBDEHHUUCYRYAWPUUCYQXTFHU
      UCYMXPWQUUDVNVPVQVLVRVMVSVTWAWEWBXCWOOXBWSWCWAXGWFXFWFWDWGWHWI $.
  $}

  ${
    $d M f w x y z $.
    $( Derive the strong version of the Axiom Scheme of Replacement used in
       ~ wfaxrep (see comments there) from ` M |=. Ax-Rep* ` .  (Contributed by
       BTernaryTau, 30-Sep-2026.) $)
    smrepsrep $p |- ( M |=. Ax-Rep* -> A. x e. M ( A. w e. M E. y e. M
        A. z e. M ( A. y ph -> z = y ) -> E. y e. M
        A. z e. M ( z e. y <-> E. w e. M ( w e. x /\ A. y ph ) ) ) ) $=
      ( vf wsmrep nfv cv wfun cdm wcel cfv wceq wal wi wral wrex wel w3a weq wa
      wb df-smrep biimpi 19.21bi srepdf ) FHZABCDEGFUIGIUIEIUIBIUICIUIDIUIGJZKE
      JZUJLMUKUJNDJOUACPZDCUBQDFRCFSEFRDCTEBTULUCEFSUDDFRCFSQBFRZGUIUMGPBCDEGFU
      EUFUGUH $.
  $}

  ${
    $d x y z $.
    $( The universe is a standard model of the Axiom of Extensionality.
       (Contributed by BTernaryTau, 2-Oct-2026.) $)
    vsmext $p |- _V |=. Ax-Ext $=
      ( vz vx vy cvv wsmext wel wb wral weq wi wal ax-ext sylbi rgen2w df-smext
      ralv mpbir ) DEABFACFGZADHZBCIZJZCDHBDHUABCDDSRAKTRAPBCALMNBCADOQ $.
  $}

  ${
    $d f w x y z $.
    $( The universe is a standard model of the strong Axiom Scheme of
       Replacement.  (Contributed by BTernaryTau, 2-Oct-2026.) $)
    vsmrep $p |- _V |=. Ax-Rep* $=
      ( vf vw vz vy vx cvv wsmrep cv wal wi wral wrex wel ralv rexv exbii bitri
      wb wex albii wfun cdm wcel cfv wceq w3a wa df-smrep ax-rep bibi2i 3imtr4i
      weq rgenw mpgbir ) FGAHZUABHZUOUBUCUPUOUDCHUEUFZDIZCDULJZCFKZDFLZBFKZCDMZ
      BEMURUGZBFLZRZCFKZDFLZJZEFKAEDCBAFUHVIEFUSCIZDSZBIZVCVDBSZRZCIZDSZVBVHUQE
      DCBUIVBVABIVLVABNVAVKBVAUTDSVKUTDOUTVJDUSCNPQTQVHVGDSVPVGDOVGVODVGVFCIVOV
      FCNVFVNCVEVMVCVDBOUJTQPQUKUMUN $.
  $}


$( (End of BTernaryTau's mathbox.) $)
