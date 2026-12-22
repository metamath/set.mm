$[ set-main.mm $]
$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Mathbox for Adrian Ducourtial
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
$)


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Propositional calculus
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  $( Biconditional version of Curry's paradox.  If some proposition ` ph `
     amounts to the self-referential statement "This very statement is
     equivalent to ` ps ` ", then ` ps ` is true.  See ~ bj-currypara in BJ's
     mathbox for the classical version.  (Contributed by Adrian Ducourtial,
     18-Mar-2025.) $)
  currybi $p |- ( ( ph <-> ( ph <-> ps ) ) -> ps ) $=
    ( wb biid biass biimpri mpbii ) AABCCZAACZBADIBCHAABEFG $.

  $( Suppose ` ph ` , ` ps ` are distinct atomic propositional formulas, and
     let ` _G ` be the smallest class of formulas for which ` T. e. _G ` and
     ` ( ch -> ph ) ` , ` ( ch -> ps ) e. _G ` for ` ch e. _G ` .  The present
     theorem is then an element of ` _G ` , and the implications occurring in
     the theorem are in one-to-one correspondence with the formulas in ` _G `
     up to logical equivalence.  In particular, the theorem itself is
     equivalent to ` T. e. _G ` .  (Contributed by Adrian Ducourtial,
     2-Oct-2025.) $)
  antnest $p |- ( ( ( ( ( ( T. -> ph ) -> ps ) -> ps ) -> ph ) -> ps ) -> ps )
    $=
    ( wtru wi wn simplim conax1 mtod syl syl11 mptru pm2.65i notnotri ) CADZBDZ
    BDZADZBDZBDZSEZATADOECATNBFTOBRBGZTQEZPTQBUARBFHZPAFIHJKTUBAEUCPAGILM $.

  $( Lemma for ~ antnestlaw3 .  (Contributed by Adrian Ducourtial,
     5-Dec-2025.) $)
  antnestlaw3lem $p |- ( -. ( ( ( ph -> ps ) -> ch ) -> ch ) -> -. ( ( ( ph ->
    ch ) -> ps ) -> ps ) ) $=
    ( wi wn conax1 simplim mtod syl jcnd pm2.21d ) ABDZCDZCDEZACDZBDBNOBNACNLEZ
    ANLCMCFZMCGHZABGIQJKNPBERABFIJ $.

  $( A law of nested antecedents.  The converse direction is a subschema of
     ~ pm2.27 .  (Contributed by Adrian Ducourtial, 5-Dec-2025.) $)
  antnestlaw1 $p |- ( ( ( ( ph -> ps ) -> ps ) -> ps ) <-> ( ph -> ps ) ) $=
    ( wi wn pm2.21 conax1 jcnd con4i pm2.27 impbii ) ABCZBCZBCZKKMKDLBKBEABFGHK
    BIJ $.

  $( A law of nested antecedents.  (Contributed by Adrian Ducourtial,
     5-Dec-2025.) $)
  antnestlaw2 $p |- ( ( ( ( ph -> ps ) -> ps ) -> ch ) <-> ( ( ( ph -> ch ) ->
    ps ) -> ch ) ) $=
    ( wi wn pm2.27 pm2.21 simplim sylcom a1dd pm2.61i conax1 jcnd con4i syl5com
    a1d con3 syl6 pm2.521g2 mpd mpdd jcn a1i impbii ) ABDZBDZCDZACDZBDZCDZUJUGU
    JEZUFCAUKUFDAUFUKABFPAEZUKBUEULUKUHBULUHUKACGPUICHIJKUICLMNUGUJUGEZCEZUKUFC
    LZUMUIUNUKDZUMUHUEBUMUHULUEUMUNUHULUOACQOABGRUFCUHSUAUIUPDUMUICUBUCTTNUD $.

  $( A law of nested antecedents.  Compare with ~ looinv .  (Contributed by
     Adrian Ducourtial, 5-Dec-2025.) $)
  antnestlaw3 $p |- ( ( ( ( ph -> ps ) -> ch ) -> ch ) <-> ( ( ( ph -> ch ) ->
    ps ) -> ps ) ) $=
    ( wi antnestlaw3lem con4i impbii ) ABDCDCDZACDBDBDZIHACBEFHIABCEFG $.


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Basic set theory
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  ${
    $d M m $.  $d V m $.  $d f g m n $.  $d f g n x $.  $d M f n x $.
    $d V f n x $.
    mirimanoffr.1 $e |- M = { x e. V | -. E. f ( f Fn _om /\ ( f ` (/) ) = x
                     /\ A. n e. _om ( f ` suc n ) e. ( f ` n ) ) } $.
    $( Relative version of ~ mirimanoff (which corresponds to the case
       ` V = _V ` ).

       Note that the definition of ` M ` presupposes that ` _om ` is available
       as a set ( ~ omex ), which is equivalent to assuming ~ ax-inf2 .
       (Contributed by Adrian Ducourtial, 13-Oct-2026.) $)
    mirimanoffr $p |- M e/ V $=
      ( vg vm wcel cv com c0 cfv wceq wral w3a wex wn eleq12d fveq1 wfn cvv a1i
      csuc cmpt omex mptex fvex fnmpti peano1 suceq fveq2d fvmpt ax-mp cbvralvw
      fveq2 wa wi rspcv peano2 syl11 3ad2ant3 imp wb eqidd fvexd fvmptd4 adantl
      eqid mpbird ralrimiva syl3an3b 3jca fneq1 eqeq1d ralbidv 3anbi123d spcedv
      eleq2 3ad2ant2 3anbi2d exbidv notbid cbvexvw notbii rabbieq elrab2 simprd
      mpbid eqeq2 sylib nexdv pm2.24 idd wo isseti simpl ralrimivw fnmpt fvmptg
      pm2.65i syl sylancr biimprd ancoms impancom ralrimiv syl5ibrcom eximdv ex
      sylan mpii mtod sylnib ianor mpjaod nelir ) DEDEIZBJZKUAZLXSMZDNZCJZUDZXS
      MZYCXSMZIZCKOZPZBQZRZXRYIBYIRXRYIGJZKUAZLYLMZLUDZXSMZNZYDYLMZYCYLMZIZCKOZ
      PZGQZYIUUBHKHJZUDZXSMZUEZKUAZLUUGMZYPNZYDUUGMZYCUUGMZIZCKOZPGUBUUGUUGUBIY
      IHKUUFUFUGUCYIUUHUUJUUNUUHYIHKUUFUUGUUEXSUHUUGVIZUIUCUUJYILKIZUUJUJHLUUFY
      PKUUGUUDLNZUUEYOXSUUDLUKULUUOYOXSUHUMUNUCYHXTYBUUFUUDXSMZIZHKOZUUNYGUUSCH
      KYCUUDNZYEUUFYFUURUVAYDUUEXSYCUUDUKULYCUUDXSUPSUOXTYBUUTPZUUMCKUVBYCKIZUQ
      UUMYDUDZXSMZYEIZUVBUVCUVFUUTXTUVCUVFURYBYDKIZUUTUVFUVCUUSUVFHYDKUUDYDNZUU
      FUVEUURYEUVHUUEUVDXSUUDYDUKULZUUDYDXSUPSUSYCUTZVAVBVCUVCUUMUVFVDUVBUVCUUK
      UVEUULYEUVCHYDUUFUVEKUUGUBUVIUVCUUGVEUVJUVCUVDXSVFVGHYCUUFYEKUUGUUDYCNZUU
      EYDXSUUDYCUKULUUOYDXSUHUMSVHVJVKVLVMYLUUGNZYMUUHYQUUJUUAUUNKYLUUGVNUVLYNU
      UIYPLYLUUGTVOUVLYTUUMCKUVLYRUUKYSUULYDYLUUGTYCYLUUGTSVPVQVRYIYPEIZUUCRZYI
      YPDIZUVMUVNUQYIYPYAIZUVOYHXTUVPYBUUPYHUVPURUJYGUVPCLKYCLNZYEYPYFYAUVQYDYO
      XSYCLUKULYCLXSUPSUSUNVBYBXTUVPUVOVDYHYADYPVSVTWIYMYNAJZNZUUAPZGQZRZUVNAYP
      EDUVRYPNZUWAUUCUWCUVTUUBGUWCUVSYQYMUUAUVRYPYNWJWAWBWCXTYAUVRNZYHPZBQZRZUW
      BAEDFUWFUWAUWEUVTBGXSYLNZXTYMUWDUVSYHUUAKXSYLVNUWHYAYNUVRLXSYLTVOUWHYGYTC
      KUWHYEYRYFYSYDXSYLTYCXSYLTSVPVQWDWEWFWGWKWHXAUCWLZXRXRRZYKRZUWKXRUWKWMXRU
      WKWNXRXRYKUQZRUWJUWKWOXRDDIZUWLXRUWMYJUWIXRUWMXSHKDUEZNZBQZYJBUWNHKDUFUGW
      PXRUWMUWPYJURXRUWMUQZUWOYIBUWQYIUWOUWNKUAZLUWNMZDNZYDUWNMZYCUWNMZIZCKOZPU
      WQUWRUWTUXDUWQXRHKOUWRUWQXRHKXRUWMWQZWRHKDUWNEUWNVIZWSXBUWQUUPXRUWTUJUXEH
      LDDKEUWNUUQDVEUXFWTXCUWQUXCCKXRUVCUWMUXCUVCXRUWMUXCURUVCXRUQZUXCUWMUXGUXA
      DUXBDUVCUVGXRUXADNUVJHYDDDKEUWNUVHDVEUXFWTXKHYCDDKEUWNUVKDVEUXFWTSXDXEXFX
      GVMUWOXTUWRYBUWTYHUXDKXSUWNVNUWOYAUWSDLXSUWNTVOUWOYGUXCCKUWOYEUXAYFUXBYDX
      SUWNTYCXSUWNTSVPVQXHXIXJXLXMUWGYKADEDUVRDNZUWFYJUXHUWEYIBUXHUWDYBXTYHUVRD
      YAWJWAWBWCFWGXNXRYKXOWKXPXAXQ $.
    $( $j usage 'mirimanoffr' avoids 'ax-reg'; $)
  $}

  ${
    $d M f n x $.
    mirimanoff.1 $e |- M = { x | -. E. f ( f Fn _om /\ ( f ` (/) ) = x /\ A. n
                    e. _om ( f ` suc n ) e. ( f ` n ) ) } $.
    $( Mirimanoff's paradox:  The class of grounded sets is not a set.  Here, a
       set ` x ` is _grounded_ if there is no infinite membership-descending
       sequence of sets beginning with ` x ` .  See Paragraph 1 of [Quine]
       p. 37 .  (Contributed by Adrian Ducourtial, 11-Oct-2026.) $)
    mirimanoff $p |- M e/ _V $=
      ( cvv cv com wfn c0 cfv wceq csuc wcel wral w3a wex wn cab crab eqtr4i
      rabab mirimanoffr ) ABCDFDBGZHIJUDKAGLCGZMUDKUEUDKNCHOPBQRZASUFAFTEUFAUBU
      AUC $.
    $( $j usage 'mirimanoff' avoids 'ax-reg'; $)
  $}

  ${
    $d V x z $.  $d M v x y z $.  $d M v w y z $.
    mirimanofffr.1 $e |- M = { x e. V | A. y ( x e. y -> E. z e. y ( z i^i y )
                      = (/) ) } $.
    $( Relative version of ~ mirimanofff (which corresponds to the case
       ` V = _V ` ).  (Contributed by Adrian Ducourtial, 28-Oct-2026.) $)
    mirimanofffr $p |- M e/ V $=
      ( vv vw wcel cv wn wa wex wrex wceq wi wal sylib exbii anbi2i pm3.24 mtbi
      ancom nex wel wral w3a cin c0 pm2.24 idd csn cvv snexg snidg eleq1 imbi1d
      wo albidv elrab2 simprbi eleq2 ineq2 eqeq1d rexeqbi1dv imbi12d spcgv syl5
      com23 sylc elsn2g ineq1 biimtrdi imp disjr bitrdi notbid rspcv syl adantr
      wb sylbid rexlimdva syld pm2.01d notbii ianor mpjaod exanali sylibr alnex
      df-rex bitr4i albii 3bitr2i df-ral xchnxbir pm4.63 ralbii eleq2w2 rexbidv
      exnal rspcva anim2i anabss7 eximi eleq1w cbvrexvw r19.41v biancomi 3anass
      imor 3ancomb 2exbii df-3an 19.41v pm4.61 3bitr3i olc elequ1 sylbir anim1i
      excom sylbi mto nelir ) DEDEIZGJZDIZKZYILZGMZYKGYIYJLYKYIUAYIYJUCUBUDYGGB
      UEZHJZCJZIZHBJZNZCYQUFZYIUGZBMZGMZYLYGYMYIYSUGZBMGMZUUBYGUUCGMZBMZUUDYGYI
      YSLZGYQNZBMZUUFYGYSYIGYQNZLZBMZUUIYGYSYNDIZHYQNZLZBMZUULYGDYQIZYSLZBMZUUP
      YGUUQYOYQUHZUIOZCYQNZKZLZBMZUUSYGUUQUVBPZBQZKZUVEYGYGKZUVHUVHYGUVHUJYGUVH
      UKYGYGUVGLZKZUVIUVHURYGDDIZKZUVKYGUVLYGUVLYODULZUHZUIOZCUVNNZUVMYGUVNUMIZ
      DUVNIZUVLUVQPDEUNDEUOZUVRUVLUVSUVQUVLUVGUVRUVSUVQPZUVLYGUVGAJZYQIZUVBPZBQ
      ZUVGADEDUWBDOZUWDUVFBUWFUWCUUQUVBUWBDYQUPUQUSFUTZVAUVFUWABUVNUMYQUVNOZUUQ
      UVSUVBUVQYQUVNDVBUVAUVPCYQUVNUWHUUTUVOUIYQUVNYOVCVDVEVFVGVHVIVJYGUVPUVMCU
      VNYGYOUVNIZLZUVPUUMKZHUVNUFZUVMUWJUVPDUVNUHZUIOZUWLYGUWIUVPUWNWAZYGUWIYOD
      OZUWOYODEVKUWPUVOUWMUIYODUVNVLVDVMVNHDUVNVOVPYGUWLUVMPZUWIYGUVSUWQUVTUWKU
      VMHDUVNYNDOUUMUVLYNDDUPVQVRVSVTWBWCWDWEUVLUVJUWGWFRYGUVGWGRWHUUQUVBBWIWJU
      VDUURBUVCYSUUQUVCYOYQIZUVAKZPZCQZUWSCYQUFZYSUVCUWRUVALZCMZKZUXCKZCQZUXAUV
      BUXDUVACYQWLWFZUXCCWKZUXFUWTCUXFUWRKUWSURZUWTUWRUVAWGZUWRUWSXLZWMWNWOUWSC
      YQWPZUWSYRCYQUWSYNYQIZYPLZHMZYRUWSUXNYPKZPZHQZKZUXRKZHMUXPUXQHYQUFZUXTUVA
      UYBUXSUXQHYQWPWFHYOYQVOWQUXRHXBUYAUXOHUXNYPWRSWOYPHYQWLWMWSZWOTSRUURUUOBU
      UQYSUUOUURUUNYSYRUUNCDYQUWPYPUUMHYQHYODWTXAXCXDXEXFVSUUOUUKBUUNUUJYSUUMYI
      HGYQHGDXGXHTSRUUHUUKBUUHYSUUJYIYSGYQXIXJSWJUUHUUEBUUHYMUUGLZGMUUEUUGGYQWL
      UUCUYDGYMYIYSXKSWMSRUUCBGYCRUUCYTGBYMYIYSXMXNRUUAYKGUUAYMYSLZYILZBMZYKYTU
      YFBYMYSYIXOSUYGUYEBMZYILYKUYEYIBXPUYHYJYIUYHYMUVBPZBQZKZYJUYKYMUXALZBMZYM
      UXBLZBMUYHUYKYMUXJCQZLZBMZUYMUYKYMUXELZBMZYMUXGLZBMUYQUYIKZBMYMUVCLZBMUYK
      UYSVUAVUBBYMUVBXQSUYIBXBVUBUYRBUVCUXEYMUXHTSXRUYTUYRBUXGUXEYMUXITSUYTUYPB
      UXGUYOYMUXFUXJCUXKWNTSWOUYLUYPBUXAUYOYMUWTUXJCUXLWNTSWMUYNUYLBUXBUXAYMUXM
      TSUYNUYEBUXBYSYMUYCTSWOUYKYHEIZKZUYKURZYJUYKVUDXSVUCUYJLVUEYIVUCUYJWGUWEU
      YJAYHEDUWBYHOZUWDUYIBVUFUWCYMUVBAGBXTUQUSFUTWQWJYAYBYDYDXFVSYEYF $.
    $( $j usage 'mirimanofffr' avoids 'ax-10' 'ax-rep' 'ax-nul' 'ax-un'
       'ax-reg' 'ax-inf2' ; $)
  $}

  ${
    $d M x y z $.
    mirimanofff.1 $e |- M = { x | A. y ( x e. y -> E. z e. y ( z i^i y ) = (/)
                     ) } $.
    $( Mirimanoff's paradox ~ mirimanoff for founded sets.  A set ` x ` is
       _founded_ if every set containing ` x ` has a minimal element under
       membership.  Compare with ~ zfreg the defining condition of ` M ` in the
       hypothesis.  (Contributed by Adrian Ducourtial, 28-Oct-2026.) $)
    mirimanofff $p |- M e/ _V $=
      ( cvv wel cv cin c0 wceq wrex wi wal cab crab rabab eqtr4i mirimanofffr )
      ABCDFDABGCHBHZIJKCTLMBNZAOUAAFPEUAAQRS $.
    $( $j usage 'mirimanofff' avoids 'ax-10' 'ax-rep' 'ax-nul' 'ax-un' 'ax-reg'
       'ax-inf2' ; $)
  $}

  ${
    $d a u v w $.  $d a f n x $.  $d a f m n w $.  $d b f n v w $.
    groundfoundeq.1 $e |- M = { x | -. E. f ( f Fn _om /\ ( f ` (/) ) = x /\ A.
                       n e. _om ( f ` suc n ) e. ( f ` n ) ) } $.
    groundfoundeq.2 $e |- N = { u | A. v ( u e. v -> E. w e. v ( w i^i v ) =
                       (/) ) } $.
    $( The class ` M ` of grounded sets is equal to the class ` N ` of founded
       sets.  See ~ mirimanoff and ~ mirimanofff for more on the notions of
       groundedness and foundedness, respectively.  Here, the direction
       ` N C_ M ` is shown by appeal to the Axiom of Dependent Choice in the
       form of ~ axdc3 .  (Contributed by Adrian Ducourtial, 14-Dec-2026.) $)
    groundfoundeq $p |- M = N $=
      ( va vb cv com c0 cfv wceq wcel wex wa wfn csuc wral w3a cab wel cin wrex
      vm wn wi wal wne simp2 peano1 fnfvelrn mpan2 3ad2ant1 eqeltrrd wb fvelrnb
      crn weq suceq fveq2d fveq2 eleq12d rspccva 3adant3 eqcoms 3ad2ant3 mpbird
      eleq2 3expib imp peano2 expcom syl adantr com12 elind rexlimdvaa ralrimiv
      ne0d sylbid rnex eleq2w2 ineq2 neeq1d raleqbi1dv anbi12d ceqsexv sylanbrc
      exsimpr df-ne ralbii ralnex bitri anbi2i exbii exanali sylib exlimiv cmpt
      vex cpw csn cdif ineq1 cvv inss2 elpwi2 jctil eldifsn sylibr fmpttd axdc3
      wf sylan2 ffn ffvelcdm eqid inex2 fvmpt elinel1 biimtrdi ralimdva 3adant2
      eleq2d 3jca eximi sylbir impbii notbii notnotb bitr4i abbii eqeq2 3anbi2d
      cbvabv exbidv notbid elequ1 imbi1d albidv 3eqtr3i 3eqtr4i ) EMZNUAZOUUHPZ
      AMZQZFMZUBZUUHPZUUMUUHPZRZFNUCZUDZESZUJZAUEZDCUFZBMZCMZUGZOQZBUVEUHZUKZCU
      LZDUEZGHUUIUUJKMZQZUURUDZESZUJZKUEKCUFZUVHUKZCULZKUEUVBUVKUVPUVSKUVPUVSUJ
      ZUJUVSUVOUVTUVOUVTUVNUVTEUVNUVQUVFOUMZBUVEUCZTZCSZUVTUVNUVEUUHVBZQZUWCTCS
      ZUWDUVNUVLUWERZUVDUWEUGZOUMZBUWEUCZUWGUVNUUJUVLUWEUUIUVMUURUNUUIUVMUUJUWE
      RZUURUUIONRUWLUONOUUHUPUQURUSUVNUWJBUWEUVNUVDUWERZUIMZUUHPZUVDQZUINUHZUWJ
      UUIUVMUWMUWQUTUURUINUVDUUHVAURUVNUWPUWJUINUVNUWNNRZUWPTZTZUWIUWNUBZUUHPZU
      WTUVDUWEUXBUVNUWSUXBUVDRZUURUUIUWSUXCUKUVMUURUWRUWPUXCUURUWRUWPUDUXCUXBUW
      ORZUURUWRUXDUWPUUQUXDFUWNNFUIVCZUUOUXBUUPUWOUXEUUNUXAUUHUUMUWNVDVEUUMUWNU
      UHVFVGVHVIUWPUURUXCUXDUTZUWRUXFUVDUWOUVDUWOUXBVMVJVKVLVNVKVOUVNUWSUXBUWER
      ZUUIUVMUWSUXGUKUURUWSUUIUXGUWRUUIUXGUKZUWPUWRUXANRZUXHUWNVPUUIUXIUXGNUXAU
      UHUPVQVRVSVTURVOWAWDWBWEWCUWCUWHUWKTCUWEUUHEXEWFUWFUVQUWHUWBUWKKUVEUWEWGU
      WAUWJBUVEUWEUWFUVFUWIOUVEUWEUVDWHWIWJWKWLWMUWFUWCCWNVRUWDUVQUVHUJZTZCSUVT
      UWCUXKCUWBUXJUVQUWBUVGUJZBUVEUCUXJUWAUXLBUVEUVFOWOWPUVGBUVEWQWRWSWTUVQUVH
      CXAWRZXBXCUVTUWDUVOUXMUWCUVOCUWCNUVEUUHXRZUVMUUOUUPLUVELMZUVEUGZXDZPZRZFN
      UCZUDZESZUVOUWBUVQUVEUVEXFZOXGXHZUXQXRUYBUWBLUVEUXPUYDUWBLCUFTZUXPUYCRZUX
      POUMZTUXPUYDRUYEUYGUYFUWAUYGBUXOUVEBLVCUVFUXPOUVDUXOUVEXIWIVHUXPUVEXJCXEZ
      UXOUVEXKXLXMUXPUYCOXNXOXPUVEUVLEFUXQUYHXQXSUYAUVNEUYAUUIUVMUURUXNUVMUUIUX
      TNUVEUUHXTURUXNUVMUXTUNUXNUXTUURUVMUXNUXTUURUXNUXSUUQFNUXNUUMNRTZUXSUUOUU
      PUVEUGZRUUQUYIUXRUYJUUOUYIUUPUVERUXRUYJQNUVEUUMUUHYALUUPUXPUYJUVEUXQUXOUU
      PUVEXIUXQYBUVEUUPUYHYCYDVRYIUUOUUPUVEYEYFYGVOYHYJYKVRXCYLYMYNUVSYOYPYQUVP
      UVAKAKAVCZUVOUUTUYKUVNUUSEUYKUVMUULUUIUURUVLUUKUUJYRYSUUAUUBYTUVSUVJKDKDV
      CZUVRUVICUYLUVQUVCUVHKDCUUCUUDUUEYTUUFIJUUG $.
    $( $j usage 'groundfoundeq' avoids 'ax-reg'; $)
  $}

  ${
    $d A x y $.
    $( A class has an element just in case it has a proper subset.
       (Contributed by Adrian Ducourtial, 26-Oct-2026.) $)
    elpssex $p |- ( E. x x e. A <-> E. y y C. A ) $=
      ( cv wcel wex wpss wss wne 0ss a1i ne0i necomd df-pss sylanbrc 0ex psseq1
      c0 syl exlimiv spcev wn wa pssnel exsimpl impbii ) ADZCEZAFZBDZCGZBFZUHUL
      AUHRCGZULUHRCHZRCIUMUNUHCJKUHCRCUGLMRCNOUKUMBRPUJRCQUASTUKUIBUKUHUGUJEUBZ
      UCAFUIAUJCUDUHUOAUESTUF $.
  $}

  ${
    $d A u y $.  $d A v w z $.  $d A v w x y $.
    $( Uniqueness of elements is equivalent to uniqueness of proper subsets.
       (Contributed by Adrian Ducourtial, 26-Oct-2026.) $)
    elpssmo $p |- ( E* x x e. A <-> E* y y C. A ) $=
      ( vu vv vw vz cv wcel wmo wpss weq wi wal wex c0 wceq wa wn imbi12d pssss
      cvv 0ex a1i sseld alrimiv eleq1w cbvmovw dfmo equequ1 spvv com12 equcomiv
      wb syl6 equequ2 imbi2d albidv exlimiv sylbi elequ1 notbid biimprcd imim2d
      alimdv syl9 impcomd exlimdv pssnel impel alsyl syl2an2 pm2.01 sylg sylibr
      ibd eq0 eqeq2 spcedv w3a csn vsnid n0ii simp1 velsn notbii ssnelpss snssi
      ex wss syl11 sylan2br com23 3imp21 noel 0ss ax-mp mpan2 psseq1 mo4 anbi1d
      vsnex eqeq1 spcv anbi2d ancomsd sylan syl2anc 3expia 3impia 3comr equcomd
      syl mt3i 3expib alrimivv impbii ) AHZCIZAJZBHZCKZBJZXTYBBDLZMZBNZDOYCXTYF
      YBYAPQZMZBNDUBPPUBIXTUCUDXTYHBXTYBYGXTYBRZEHZYAIZSZENYGYIYKYLMZYLEYBYKYJC
      IZMZENXTYNYLMZENZYMENYBYOEYBYACYJYACUAUEUFXTFHZCIZYRYAIZSZRZFOYQYBXTUUBYQ
      FXTUUAYSYQXTYSYNEFLZMZENZUUAYQXTYNEJZYSUUEMZXSYNAEAECUGZUHUUFYNEGLZMZENZG
      OUUGYNEGUIUUKUUGGYSUUKUUEYSUUKUUEYSUUKGFLZUUKUUEUNYSUUKFGLZUULUUKYSUUMUUJ
      YSUUMMEFUUCYNYSUUIUUMEFCUGEFGUJTUKULFGUMUOUULUUJUUDEUULUUIUUCYNGFEUPUQURU
      OVPULUSUTUTUUAUUDYPEUUAUUCYLYNUUCYLUUAUUCYKYTEFBVAVBVCVDVEVFVGVHFYACVIVJY
      KYNYLEVKVLYKVMVNEYAVQVOWIUFDHZPQZYEYHBUUOYDYGYBUUNPYAVRUQURVSYBBDUIVOYCXS
      YNRZAELZMZENANXTYCUURAEYCXSYNUUQYCXSYNVTEAXSYNYCEALZXSYNYCVTUUSXRWAZPQZXR
      UUTAWBWCXSYNYCUUSSZUVAMUUPUVBYCUVAXSYNUVBYCUVAMZXSYNUVBVTXSUUTCKZUVCXSYNU
      VBWDYNXSUVBUVDYNUVBXSUVDYNUVBXSUVDMZUVBYNYJUUTIZSZUVEUVFUUSEXRWEWFUUTCWJY
      NUVGRUVDXSUUTCYJWGXRCWHWKWLWIWMWNXSPCKZUVDUVCXSXRPISZUVHXRWOPCWJXSUVIRUVH
      MCWPPCXRWGWQWRYCUVHUVDRUVAYCUVDUVHUVAYCUVDYRCKZRZUUTYRQZMZFNZUVDUVHRZUVAM
      ZYCYBUVJRZBFLZMZFNZBNUVNYBUVJBFYAYRCWSWTUVTUVNBUUTAXBYAUUTQZUVSUVMFUWAUVQ
      UVKUVRUVLUWAYBUVDUVJYAUUTCWSXAYAUUTYRXCTURXDUTUVMUVPFPUCYRPQZUVKUVOUVLUVA
      UWBUVJUVHUVDYRPCWSXEYRPUUTVRTXDXMXFULXGXHXIWMXJXNXKXLXOXPXSYNAEUUHWTVOXQ
      $.
  $}

  ${
    $d A x y $.
    $( A class has a unique element just in case it has a unique proper subset.
       (Contributed by Adrian Ducourtial, 26-Oct-2026.) $)
    elpsseu $p |- ( E! x x e. A <-> E! y y C. A ) $=
      ( cv wcel wex wmo wa wpss weu elpssex elpssmo anbi12i df-eu 3bitr4i ) ADC
      EZAFZPAGZHBDCIZBFZSBGZHPAJSBJQTRUAABCKABCLMPANSBNO $.
  $}


$(
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
  Descriptive set theory
=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=-=
$)

  $c PolTop $.  $( Constant for the class of Polish topologies $)

  $( Extend class notation to include the class of Polish topologies. $)
  cpolt $a class PolTop $.

  ${
    $d j x m $.
    $( Define the class of "Polish topologies," which are the topologies of
       Polish spaces.  By a _Polish space_, we mean a topological space that is
       separable (has a countable dense subset) and completely metrizable
       (whose topology is induced by a complete metric on the base set).
       (Contributed by Adrian Ducourtial, 17-Nov-2026.) $)
    df-polt $a |- PolTop = { j e. Top | ( E. x ( x C_ U. j /\ x ~<_ _om /\ ( (
               cls ` j ) ` x ) = U. j ) /\ E. m e. ( CMet ` U. j ) j = (
               MetOpen ` m ) ) } $.
  $}

  $c Sgm0 $.  $( Constant for the hierarchy of sigma-zero pointclasses $)

  $( Extend class notation to include the hierarchy of sigma-zero
     pointclasses. $)
  csgm0 $a class Sgm0 $.

  ${
    $d j s x y z $.
    $( Define the sigma-zero pointclasses of a topology ` j ` .  For
       ` u = 1o ` , the pointclass ` ( ( Sgm0 `` j ) `` u ) ` is the class of
       open sets of ` j ` , while for ` u ` greater than ` 1o ` , it is defined
       recursively as the class of countable unions of complements of sets in
       any prior pointclasses.  See Subsection 11.B of [Kechris] p. 68.

       The sigma-zero pointclasses constitute one half of the Borel hierarchy
       over ` j ` , the other half being given by ` ( Pi0 `` j ) ` ; see
       ~ df-pi0 .  This construction is most useful when ` j ` is metrizable.

       Note that the Borel pointclasses are traditionally defined over the
       positive ordinal numbers, beginning with ` 1o e. On ` .  For simplicity,
       we here define them over all the ordinals, setting
       ` ( ( Sgm0 `` j ) `` (/) ) = j ` (which does not alter the outcome of
       the rest of the construction).  (Contributed by Adrian Ducourtial,
       17-Nov-2026.) $)
    df-sgm0 $a |- Sgm0 = ( j e. Top |-> recs ( ( s e. _V |-> if ( dom s C_ 1o ,
               j , { x | E. y e. ~P U. ran s ( y ~<_ _om /\ x = U_ z e. y ( U.
               j \ z ) ) } ) ) ) ) $.
  $}

  $c Pi0 $.  $( Constant for the hierarchy of pi-zero pointclasses $)

  $( Extend class notation to include the hierarchy of pi-zero pointclasses. $)
  cpi0 $a class Pi0 $.

  ${
    $d j x y $.
    $( Define the pi-zero pointclasses of a topology ` j ` .  For ordinal
       ` u ` , the pointsets in ` ( ( Pi0 `` j ) `` u ) ` are precisely the
       complements (relative to ` j ` ) of the pointsets in
       ` ( ( Sgm0 `` j ) `` u ) ` .  See Subsection 11.B of [Kechris] p. 68.

       The pi-zero pointclasses constitute one half of the Borel hierarchy over
       ` j ` , the other half being given by ` ( Sgm0 `` j ) ` ; see
       ~ df-sgm0 .  This construction is most useful when ` j ` is metrizable.

       Note that the Borel pointclasses are traditionally defined over the
       positive ordinal numbers, beginning with ` 1o e. On ` .  For simplicity,
       we here define them over all the ordinals, setting
       ` ( ( Pi0 `` j ) `` (/) ) = j ` (which does not alter the outcome of the
       rest of the construction).  (Contributed by Adrian Ducourtial,
       17-Nov-2026.) $)
    df-pi0 $a |- Pi0 = ( j e. Top |-> ( x e. On |-> { y e. ~P U. j | ( U. j \ y
              ) e. ( ( Sgm0 ` j ) ` x ) } ) ) $.
  $}


$( (End of Adrian Ducourtial's mathbox.) $)
