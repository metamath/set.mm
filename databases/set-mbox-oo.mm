$[ set-main.mm $]
$(
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#
  Mathbox for Owen Orger
#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#*#

  Contributor: Owen Orger (OO), with AI assistance from OpenAI Codex
  for statements, proofs, naming, descriptions, and verification.

$)

  $( Zero differs from the sum of one and one.  Proof supplied by Owen Orger.
     AI assistance from OpenAI Codex in preparation and verification.
     (Contributed by Owen Orger, 11-Nov-2026.) $)
  0ne1p1 $p |- 0 =/= ( 1 + 1 ) $=
    ( cc0 c2 c1 caddc co 0ne2 1p1e2 neeqtrri ) ABCCDEFGH $.

  $( One differs from the sum of one and one.  Proof supplied by Owen Orger.
     AI assistance from OpenAI Codex in preparation and verification.
     (Contributed by Owen Orger, 11-Nov-2026.) $)
  1ne1p1 $p |- 1 =/= ( 1 + 1 ) $=
    ( c1 c2 caddc co 1ne2 1p1e2 neeqtrri ) ABAACDEFG $.

  ${
    sylcon3i.1 $e |- ( ph -> ps ) $.
    sylcon3i.2 $e |- ( ps -> ch ) $.
    $( Contraposition of a chain of two implications.  Proof prepared with AI
       assistance from OpenAI Codex.  (Contributed by Owen Orger,
       11-Nov-2026.) $)
    sylcon3i $p |- ( -. ch -> -. ph ) $=
      ( syl con3i ) ACABCDEFG $.
  $}

  ${
    mp2banri.1 $e |- ( ph -> ps ) $.
    mp2banri.2 $e |- ( ps -> ch ) $.
    mp2banri.3 $e |- ph $.
    $( Derive the end of an implication chain and conjoin its initial
       assertion.  Proof supplied by Owen Orger.  AI assistance from OpenAI
       Codex in preparation and verification.  (Contributed by Owen Orger,
       11-Nov-2026.) $)
    mp2banri $p |- ( ch /\ ph ) $=
      ( mp2b pm3.2i ) CAABCFDEGFH $.
  $}

  ${
    3syljci.1 $e |- ( ph -> ps ) $.
    3syljci.2 $e |- ( ps -> ch ) $.
    3syljci.3 $e |- ( th -> ph ) $.
    $( A three-link implication chain retaining both intermediate and final
       consequences.  Proof supplied by Owen Orger.  AI assistance from OpenAI
       Codex in preparation and verification.  (Contributed by Owen Orger,
       11-Nov-2026.) $)
    3syljci $p |- ( th -> ( ps /\ ch ) ) $=
      ( syl jccir ) DBCDABGEHFI $.
  $}

  ${
    3sylcon3i.1 $e |- ( ph -> ps ) $.
    3sylcon3i.2 $e |- ( ch -> th ) $.
    3sylcon3i.3 $e |- ( ps -> ch ) $.
    $( Contraposition of a three-link implication chain.  Proof prepared with
       AI assistance from OpenAI Codex.  (Contributed by Owen Orger,
       11-Nov-2026.) $)
    3sylcon3i $p |- ( -. th -> -. ph ) $=
      ( syl con3i ) ADACDABCEGHFHI $.
  $}


  ${
    4sylcon3i.1 $e |- ( ph -> ps ) $.
    4sylcon3i.2 $e |- ( ps -> ch ) $.
    4sylcon3i.3 $e |- ( ch -> th ) $.
    4sylcon3i.4 $e |- ( th -> ta ) $.
    $( Contraposition of a four-link implication chain.  Proof supplied by Owen
       Orger.  AI assistance from OpenAI Codex in preparation and verification.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    4sylcon3i $p |- ( -. ta -> -. ph ) $=
      ( wn 3sylcon3i nsyl ) EJBABCDEGIHKFL $.
  $}

  ${
    2bicon3i.1 $e |- ( ph <-> ps ) $.
    2bicon3i.2 $e |- ( ps <-> ch ) $.
    $( Contraposition of the forward implication of two chained equivalences.
       Proof prepared with AI assistance from OpenAI Codex.  (Contributed by
       Owen Orger, 11-Nov-2026.) $)
    2bicon3i $p |- ( -. ch -> -. ph ) $=
      ( sylbb con3i ) ACABCDEFG $.
  $}

  ${
    syljcai.1 $e |- ( ph -> ps ) $.
    syljcai.2 $e |- ( ph -> ch ) $.
    syljcai.3 $e |- ( ch -> th ) $.
    $( Extend one consequence of an antecedent and conjoin it with another
       consequence.  Proof supplied by Owen Orger.  AI assistance from OpenAI
       Codex in preparation and verification.  (Contributed by Owen Orger,
       11-Nov-2026.) $)
    syljcai $p |- ( ph -> ( ps /\ th ) ) $=
      ( syl jca ) ABDEACDFGHI $.
  $}

  ${
    syljca2i.1 $e |- ( ph -> ps ) $.
    syljca2i.2 $e |- ( ps -> ch ) $.
    syljca2i.3 $e |- ( ph -> th ) $.
    $( Extend the first consequence of an antecedent and conjoin it with a
       second consequence.  Proof supplied by Owen Orger.  AI assistance from
       OpenAI Codex in preparation and verification.  (Contributed by Owen
       Orger, 11-Nov-2026.) $)
    syljca2i $p |- ( ph -> ( ch /\ th ) ) $=
      ( syl jca ) ACDABCEFHGI $.
  $}

  ${
    sylibjcai.1 $e |- ( ph <-> ps ) $.
    sylibjcai.2 $e |- ( ch -> ph ) $.
    $( Conjoin a consequence of an antecedent with an equivalent consequence.
       Proof supplied by Owen Orger.  AI assistance from OpenAI Codex in
       preparation and verification.  (Contributed by Owen Orger,
       11-Nov-2026.) $)
    sylibjcai $p |- ( ch -> ( ph /\ ps ) ) $=
      ( sylib jca ) CABECABEDFG $.
  $}

  ${
    3bian12i.1 $e |- ( ph <-> ps ) $.
    3bian12i.2 $e |- ( ps <-> ch ) $.
    3bian12i.3 $e |- ( th <-> ta ) $.
    $( Replace both conjuncts using two consecutive equivalences on the left
       and one on the right.  Proof supplied by Owen Orger.  AI assistance from
       OpenAI Codex in preparation and verification.  (Contributed by Owen
       Orger, 11-Nov-2026.) $)
    3bian12i $p |- ( ( ph /\ th ) <-> ( ch /\ ta ) ) $=
      ( bitri anbi12i ) ACDEABCFGIHJ $.
  $}

  ${
    sylor12i.1 $e |- ( ph -> ps ) $.
    sylor12i.2 $e |- ( ps -> ch ) $.
    sylor12i.3 $e |- ( th -> ta ) $.
    $( Map both disjuncts using an implication chain on the left.  Proof
       supplied by Owen Orger.  AI assistance from OpenAI Codex in preparation
       and verification.  (Contributed by Owen Orger, 11-Nov-2026.) $)
    sylor12i $p |- ( ( ph \/ th ) -> ( ch \/ ta ) ) $=
      ( syl orim12i ) ACDEABCFGIHJ $.
  $}

  ${
    sylan12i.1 $e |- ( ph -> ps ) $.
    sylan12i.2 $e |- ( ps -> ch ) $.
    sylan12i.3 $e |- ( th -> ta ) $.
    $( Map both conjuncts using an implication chain on the left.  Proof
       supplied by Owen Orger.  AI assistance from OpenAI Codex in preparation
       and verification.  (Contributed by Owen Orger, 11-Nov-2026.) $)
    sylan12i $p |- ( ( ph /\ th ) -> ( ch /\ ta ) ) $=
      ( syl anim12i ) ACDEABCFGIHJ $.
  $}

  ${
    sylcycbii.1 $e |- ( ph -> ps ) $.
    sylcycbii.2 $e |- ( ps -> ch ) $.
    sylcycbii.3 $e |- ( ch -> ph ) $.
    $( An implication cycle yields an equivalence between its first and third
       formulas.  Proof supplied by Owen Orger.  AI assistance from OpenAI
       Codex in preparation and verification.  (Contributed by Owen Orger,
       11-Nov-2026.) $)
    sylcycbii $p |- ( ph <-> ch ) $=
      ( syl impbii ) ACABCDEGFH $.
  $}

  ${
    unssstri.1 $e |- A C_ C $.
    unssstri.2 $e |- B C_ C $.
    unssstri.3 $e |- C C_ D $.
    $( The union of two subclasses remains a subclass after enlarging their
       common upper bound.  Proof supplied by Owen Orger.  AI assistance from
       OpenAI Codex in preparation and verification.  (Contributed by Owen
       Orger, 11-Nov-2026.) $)
    unssstri $p |- ( A u. B ) C_ D $=
      ( cun unssi sstri ) ABHCDABCEFIGJ $.
  $}

  ${
    ssintr2i.1 $e |- A C_ B $.
    ssintr2i.2 $e |- A C_ C $.
    ssintr2i.3 $e |- C C_ D $.
    $( Extend one of two subclass bounds and intersect the resulting bounds.
       Proof supplied by Owen Orger.  AI assistance from OpenAI Codex in
       preparation and verification.  (Contributed by Owen Orger,
       11-Nov-2026.) $)
    ssintr2i $p |- A C_ ( B i^i D ) $=
      ( sstri ssini ) ABDEACDFGHI $.
  $}

  ${
    ssintr1i.1 $e |- A C_ B $.
    ssintr1i.2 $e |- B C_ C $.
    ssintr1i.3 $e |- A C_ D $.
    $( Intersect a direct subclass bound with the endpoint of another subclass
       chain.  Proof supplied by Owen Orger.  AI assistance from OpenAI Codex
       in preparation and verification.  (Contributed by Owen Orger,
       11-Nov-2026.) $)
    ssintr1i $p |- A C_ ( C i^i D ) $=
      ( sstri ssini ) ACDABCEFHGI $.
  $}

  ${
    unssintr2i.1 $e |- A C_ C $.
    unssintr2i.2 $e |- B C_ C $.
    unssintr2i.3 $e |- C C_ D $.
    unssintr2i.4 $e |- C C_ E $.
    $( The union of two classes with a common bound lies in the intersection of
       two further bounds.  Proof prepared with AI assistance from OpenAI
       Codex.  (Contributed by Owen Orger, 11-Nov-2026.) $)
    unssintr2i $p |- ( A u. B ) C_ ( D i^i E ) $=
      ( cun unssi sstri ssini ) ABJZDENCDABCFGKZHLNCEOILM $.
  $}

  ${
    elss2tri.1 $e |- A e. B $.
    elss2tri.2 $e |- B C_ C $.
    elss2tri.3 $e |- C C_ D $.
    $( Transport membership through two consecutive subclass inclusions.  Proof
       supplied by Owen Orger.  AI assistance from OpenAI Codex in preparation
       and verification.  (Contributed by Owen Orger, 11-Nov-2026.) $)
    elss2tri $p |- A e. D $=
      ( sselii ) CDAGBCAFEHH $.
  $}

  ${
    eleqssii.1 $e |- A e. B $.
    eleqssii.2 $e |- B = C $.
    eleqssii.3 $e |- C C_ D $.
    $( Transport membership by equality of the containing class and then by
       inclusion.  Proof supplied by Owen Orger.  AI assistance from OpenAI
       Codex in preparation and verification.  (Contributed by Owen Orger,
       11-Nov-2026.) $)
    eleqssii $p |- A e. D $=
      ( eleqtri sselii ) CDAGABCEFHI $.
  $}

  ${
    elssini.1 $e |- A e. B $.
    elssini.2 $e |- A e. C $.
    elssini.3 $e |- B C_ D $.
    $( Enlarge one of two containing classes and intersect the resulting
       containers.  Proof supplied by Owen Orger.  AI assistance from OpenAI
       Codex in preparation and verification.  (Contributed by Owen Orger,
       11-Nov-2026.) $)
    elssini $p |- A e. ( D i^i C ) $=
      ( sselii elini ) ADCBDAGEHFI $.
  $}

  ${
    eqelssii.1 $e |- A = B $.
    eqelssii.2 $e |- B e. C $.
    eqelssii.3 $e |- C C_ D $.
    $( Replace an element by an equal class and enlarge its containing class.
       Proof supplied by Owen Orger.  AI assistance from OpenAI Codex in
       preparation and verification.  (Contributed by Owen Orger,
       11-Nov-2026.) $)
    eqelssii $p |- A e. D $=
      ( eqeltri sselii ) CDAGABCEFHI $.
  $}

  ${
    elelssini.1 $e |- A e. B $.
    elelssini.2 $e |- B = C $.
    elelssini.3 $e |- A e. D $.
    elelssini.4 $e |- D C_ E $.
    $( Transport two memberships, one by equality and the other by inclusion,
       and intersect the containers.  Proof supplied by Owen Orger.  AI
       assistance from OpenAI Codex in preparation and verification.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    elelssini $p |- A e. ( C i^i E ) $=
      ( eleqtri sselii elini ) ACEABCFGJDEAIHKL $.
  $}

  ${
    nnaddcli.1 $e |- A e. NN $.
    nnaddcli.2 $e |- B e. NN $.
    $( Closure of addition of positive integers, in inference form.  Inference
       associated with ~ nnaddcl .  The multiplication counterpart is the
       existing ~ nnmulcli .  Proof supplied by Owen Orger.  AI-assisted
       naming, description, and verification by OpenAI Codex.  (Contributed by
       Owen Orger, 11-Nov-2026.) $)
    nnaddcli $p |- ( A + B ) e. NN $=
      ( cn wcel wa caddc co pm3.2i nnaddcl ax-mp ) AEFZBEFZGABHIEFMNCDJABKL $.
  $}

  ${
    nnaddmulcli.1 $e |- A e. NN $.
    nnaddmulcli.2 $e |- B e. NN $.
    nnaddmulcli.3 $e |- C e. NN $.
    $( The product of the sum of two positive integers and a third positive
       integer is a positive integer.  Proof prepared with AI assistance from
       OpenAI Codex.  (Contributed by Owen Orger, 11-Nov-2026.) $)
    nnaddmulcli $p |- ( ( A + B ) x. C ) e. NN $=
      ( caddc co nnaddcli nnmulcli ) ABGHCABDEIFJ $.
  $}

  ${
    nnmuladdcli.1 $e |- A e. NN $.
    nnmuladdcli.2 $e |- B e. NN $.
    nnmuladdcli.3 $e |- C e. NN $.
    $( The sum of the product of two positive integers and a third positive
       integer is a positive integer.  Proof prepared with AI assistance from
       OpenAI Codex.  (Contributed by Owen Orger, 11-Nov-2026.) $)
    nnmuladdcli $p |- ( ( A x. B ) + C ) e. NN $=
      ( cmul co nnmulcli nnaddcli ) ABGHCABDEIFJ $.
  $}

  ${
    remuladdcli.1 $e |- A e. RR $.
    remuladdcli.2 $e |- B e. RR $.
    remuladdcli.3 $e |- C e. RR $.
    $( The sum of a product of real numbers and a real number is real.  Proof
       prepared with AI assistance from OpenAI Codex.  (Contributed by Owen
       Orger, 11-Nov-2026.) $)
    remuladdcli $p |- ( ( A x. B ) + C ) e. RR $=
      ( cmul co cr wcel caddc remulcl mp2an readdcl ) ABGHZIJZCIJOCKHIJAIJBIJPD
      EABLMFOCNM $.
  $}

  ${
    resubmulcli.1 $e |- A e. RR $.
    resubmulcli.2 $e |- B e. RR $.
    resubmulcli.3 $e |- C e. RR $.
    $( The product of a difference of real numbers and a real number is real.
       Proof prepared with AI assistance from OpenAI Codex.  (Contributed by
       Owen Orger, 11-Nov-2026.) $)
    resubmulcli $p |- ( ( A - B ) x. C ) e. RR $=
      ( cmin co cr wcel cmul resubcl mp2an remulcl ) ABGHZIJZCIJOCKHIJAIJBIJPDE
      ABLMFOCNM $.
  $}

  ${
    readdsubcli.1 $e |- A e. RR $.
    readdsubcli.2 $e |- B e. RR $.
    readdsubcli.3 $e |- C e. RR $.
    $( The difference of a sum of real numbers and a real number is real.
       Proof prepared with AI assistance from OpenAI Codex.  (Contributed by
       Owen Orger, 11-Nov-2026.) $)
    readdsubcli $p |- ( ( A + B ) - C ) e. RR $=
      ( caddc co cr wcel cmin readdcl mp2an resubcl ) ABGHZIJZCIJOCKHIJAIJBIJPD
      EABLMFOCNM $.
  $}

  ${
    re2sqaddcli.1 $e |- A e. RR $.
    re2sqaddcli.2 $e |- B e. RR $.
    $( The sum of the squares of two real numbers is real.  Proof prepared with
       AI assistance from OpenAI Codex.  (Contributed by Owen Orger,
       11-Nov-2026.) $)
    re2sqaddcli $p |- ( ( A ^ 2 ) + ( B ^ 2 ) ) e. RR $=
      ( c2 cexp co cr wcel caddc resqcl ax-mp readdcl mp2an ) AEFGZHIZBEFGZHIZO
      QJGHIAHIPCAKLBHIRDBKLOQMN $.
  $}

  ${
    nnreaddmulcni.1 $e |- A e. NN $.
    nnreaddmulcni.2 $e |- B e. RR $.
    nnreaddmulcni.3 $e |- C e. CC $.
    $( The product of a sum of a positive integer and a real number with a
       complex number is complex.  Proof prepared with AI assistance from
       OpenAI Codex.  (Contributed by Owen Orger, 11-Nov-2026.) $)
    nnreaddmulcni $p |- ( ( A + B ) x. C ) e. CC $=
      ( caddc co nncni recni addcli mulcli ) ABGHCABADIBEJKFL $.
  $}

  ${
    addasscom23i.1 $e |- A e. CC $.
    addasscom23i.2 $e |- B e. CC $.
    addasscom23i.3 $e |- C e. CC $.
    $( Reassociate a sum of three complex numbers and interchange its last two
       terms.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    addasscom23i $p |- ( ( A + B ) + C ) = ( A + ( C + B ) ) $=
      ( caddc co addassi addcomi oveq2i eqtri ) ABGHCGHABCGHZGHACBGHZGHABCDEFIM
      NAGBCEFJKL $.
  $}

  ${
    addcomass12i.1 $e |- A e. CC $.
    addcomass12i.2 $e |- B e. CC $.
    addcomass12i.3 $e |- C e. CC $.
    $( Interchange the first two terms of a sum of three complex numbers and
       reassociate.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    addcomass12i $p |- ( ( A + B ) + C ) = ( B + ( A + C ) ) $=
      ( caddc co addcomi oveq1i addassi eqtri ) ABGHZCGHBAGHZCGHBACGHGHMNCGABDE
      IJBACEDFKL $.
  $}

  ${
    addrot3i.1 $e |- A e. CC $.
    addrot3i.2 $e |- B e. CC $.
    addrot3i.3 $e |- C e. CC $.
    $( Cyclically permute three complex summands with left-associated output.
       Proof prepared with AI assistance from OpenAI Codex.  (Contributed by
       Owen Orger, 11-Nov-2026.) $)
    addrot3i $p |- ( ( A + B ) + C ) = ( ( C + A ) + B ) $=
      ( caddc co addcli addcomi addassi eqcomi eqtri ) ABGHZCGHCNGHZCAGHBGHZNCA
      BDEIFJPOCABFDEKLM $.
  $}

  ${
    mulasscom23i.1 $e |- A e. CC $.
    mulasscom23i.2 $e |- B e. CC $.
    mulasscom23i.3 $e |- C e. CC $.
    $( Reassociate a product of three complex numbers and interchange its last
       two factors.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    mulasscom23i $p |- ( ( A x. B ) x. C ) = ( A x. ( C x. B ) ) $=
      ( cmul co mulassi mulcomi oveq2i eqtri ) ABGHCGHABCGHZGHACBGHZGHABCDEFIMN
      AGBCEFJKL $.
  $}

  ${
    mulcomass12i.1 $e |- A e. CC $.
    mulcomass12i.2 $e |- B e. CC $.
    mulcomass12i.3 $e |- C e. CC $.
    $( Interchange the first two factors of a product of three complex numbers
       and reassociate.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    mulcomass12i $p |- ( ( A x. B ) x. C ) = ( B x. ( A x. C ) ) $=
      ( cmul co mulcomi oveq1i mulassi eqtri ) ABGHZCGHBAGHZCGHBACGHGHMNCGABDEI
      JBACEDFKL $.
  $}

  ${
    mulrot3i.1 $e |- A e. CC $.
    mulrot3i.2 $e |- B e. CC $.
    mulrot3i.3 $e |- C e. CC $.
    $( Cyclically permute three complex factors with left-associated output.
       Proof prepared with AI assistance from OpenAI Codex.  (Contributed by
       Owen Orger, 11-Nov-2026.) $)
    mulrot3i $p |- ( ( A x. B ) x. C ) = ( ( C x. A ) x. B ) $=
      ( cmul co mulcli mulcomi mulassi eqcomi eqtri ) ABGHZCGHCNGHZCAGHBGHZNCAB
      DEIFJPOCABFDEKLM $.
  $}

  ${
    adddirevi.1 $e |- A e. CC $.
    adddirevi.2 $e |- B e. CC $.
    adddirevi.3 $e |- C e. CC $.
    $( Distribute multiplication over a sum and reverse the two resulting
       summands.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    adddirevi $p |- ( A x. ( B + C ) ) = ( ( A x. C ) + ( A x. B ) ) $=
      ( caddc co cmul adddii mulcli addcomi eqtri ) ABCGHIHABIHZACIHZGHONGHABCD
      EFJNOABDEKACDFKLM $.
  $}

  ${
    adddircomi.1 $e |- A e. CC $.
    adddircomi.2 $e |- B e. CC $.
    adddircomi.3 $e |- C e. CC $.
    $( Distribute a product with a sum on the left and commute both resulting
       products.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    adddircomi $p |- ( ( A + B ) x. C ) = ( ( C x. A ) + ( C x. B ) ) $=
      ( caddc co cmul adddiri mulcomi oveq12i eqtri ) ABGHCIHACIHZBCIHZGHCAIHZC
      BIHZGHABCDEFJNPOQGACDFKBCEFKLM $.
  $}

  ${
    add0mulcomi.1 $e |- A e. CC $.
    add0mulcomi.2 $e |- B e. CC $.
    $( Remove an additive zero inside a product and interchange the factors.
       Proof prepared with AI assistance from OpenAI Codex.  (Contributed by
       Owen Orger, 11-Nov-2026.) $)
    add0mulcomi $p |- ( ( A + 0 ) x. B ) = ( B x. A ) $=
      ( cc0 caddc co cmul addridi oveq1i mulcomi eqtri ) AEFGZBHGABHGBAHGMABHAC
      IJABCDKL $.
  $}

  ${
    mul1addcomi.1 $e |- A e. CC $.
    mul1addcomi.2 $e |- B e. CC $.
    $( Remove a multiplicative identity inside a sum and interchange the
       summands.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    mul1addcomi $p |- ( ( A x. 1 ) + B ) = ( B + A ) $=
      ( c1 cmul co caddc mulridi oveq1i addcomi eqtri ) AEFGZBHGABHGBAHGMABHACI
      JABCDKL $.
  $}

  ${
    3letri.1 $e |- A e. RR $.
    3letri.2 $e |- B e. RR $.
    3letri.3 $e |- C e. RR $.
    3letri.4 $e |- D e. RR $.
    3letri.5 $e |- A <_ B $.
    3letri.6 $e |- B <_ C $.
    3letri.7 $e |- C <_ D $.
    $( Transitivity along three consecutive non-strict inequalities of real
       numbers.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    3letri $p |- A <_ D $=
      ( cle wbr letri mp2an ) ACLMZCDLMADLMABLMBCLMPIJABCEFGNOKACDEGHNO $.
  $}

  ${
    ltleaddtri.1 $e |- A e. RR $.
    ltleaddtri.2 $e |- B e. RR $.
    ltleaddtri.3 $e |- C e. RR $.
    ltleaddtri.4 $e |- D e. RR $.
    ltleaddtri.5 $e |- A < B $.
    ltleaddtri.6 $e |- B <_ C $.
    $( Translate a strict then non-strict inequality chain by a real number.
       Proof prepared with AI assistance from OpenAI Codex.  (Contributed by
       Owen Orger, 11-Nov-2026.) $)
    ltleaddtri $p |- ( A + D ) < ( C + D ) $=
      ( clt wbr caddc co cle ltletri mp2an ltadd1i mpbi ) ACKLZADMNCDMNKLABKLBC
      OLTIJABCEFGPQACDEGHRS $.
  $}

  ${
    leltaddtri.1 $e |- A e. RR $.
    leltaddtri.2 $e |- B e. RR $.
    leltaddtri.3 $e |- C e. RR $.
    leltaddtri.4 $e |- D e. RR $.
    leltaddtri.5 $e |- A <_ B $.
    leltaddtri.6 $e |- B < C $.
    $( Translate a non-strict then strict inequality chain by a real number.
       Proof prepared with AI assistance from OpenAI Codex.  (Contributed by
       Owen Orger, 11-Nov-2026.) $)
    leltaddtri $p |- ( A + D ) < ( C + D ) $=
      ( clt wbr caddc co cle lelttri mp2an ltadd1i mpbi ) ACKLZADMNCDMNKLABOLBC
      KLTIJABCEFGPQACDEGHRS $.
  $}

  ${
    2ltaddtri.1 $e |- A e. RR $.
    2ltaddtri.2 $e |- B e. RR $.
    2ltaddtri.3 $e |- C e. RR $.
    2ltaddtri.4 $e |- D e. RR $.
    2ltaddtri.5 $e |- A < B $.
    2ltaddtri.6 $e |- B < C $.
    $( Translate a chain of two strict inequalities by a real number.  Proof
       prepared with AI assistance from OpenAI Codex.  (Contributed by Owen
       Orger, 11-Nov-2026.) $)
    2ltaddtri $p |- ( A + D ) < ( C + D ) $=
      ( clt wbr caddc co lttri mp2an ltadd1i mpbi ) ACKLZADMNCDMNKLABKLBCKLSIJA
      BCEFGOPACDEGHQR $.
  $}


  ${
    letrsubge0i.1 $e |- A e. RR $.
    letrsubge0i.2 $e |- B e. RR $.
    letrsubge0i.3 $e |- C e. RR $.
    letrsubge0i.4 $e |- A <_ B $.
    letrsubge0i.5 $e |- B <_ C $.
    $( The difference of the endpoints of a non-strict inequality chain is
       nonnegative.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    letrsubge0i $p |- 0 <_ ( C - A ) $=
      ( cc0 cmin co cle wbr letri mp2an subge0i mpbir ) ICAJKLMACLMZABLMBCLMRGH
      ABCDEFNOCAFDPQ $.
  $}

  ${
    sqaddge0i.1 $e |- A e. RR $.
    sqaddge0i.2 $e |- B e. RR $.
    $( The sum of two squares of real numbers is nonnegative.  Proof prepared
       with AI assistance from OpenAI Codex.  (Contributed by Owen Orger,
       11-Nov-2026.) $)
    sqaddge0i $p |- 0 <_ ( ( A ^ 2 ) + ( B ^ 2 ) ) $=
      ( cc0 c2 cexp co cle wbr caddc sqge0i cr wcel resqcl ax-mp addge0i mp2an
      ) EAFGHZIJEBFGHZIJESTKHIJACLBDLSTAMNSMNCAOPBMNTMNDBOPQR $.
  $}

  ${
    sqmulge0i.1 $e |- A e. RR $.
    sqmulge0i.2 $e |- B e. RR $.
    $( The product of two squares of real numbers is nonnegative.  Proof
       prepared with AI assistance from OpenAI Codex.  (Contributed by Owen
       Orger, 11-Nov-2026.) $)
    sqmulge0i $p |- 0 <_ ( ( A ^ 2 ) x. ( B ^ 2 ) ) $=
      ( cc0 c2 cexp co cle wbr cmul sqge0i cr wcel resqcl ax-mp mulge0i mp2an )
      EAFGHZIJEBFGHZIJESTKHIJACLBDLSTAMNSMNCAOPBMNTMNDBOPQR $.
  $}

  ${
    ltletrnei.1 $e |- A e. RR $.
    ltletrnei.2 $e |- B e. RR $.
    ltletrnei.3 $e |- C e. RR $.
    ltletrnei.4 $e |- A < B $.
    ltletrnei.5 $e |- B <_ C $.
    $( The endpoints of a strict then non-strict inequality chain are unequal.
       Proof prepared with AI assistance from OpenAI Codex.  (Contributed by
       Owen Orger, 11-Nov-2026.) $)
    ltletrnei $p |- A =/= C $=
      ( clt wbr cle ltletri mp2an ltneii ) ACDABIJBCKJACIJGHABCDEFLMN $.
  $}

  ${
    readdmulcld.1 $e |- ( ph -> A e. RR ) $.
    readdmulcld.2 $e |- ( ph -> B e. RR ) $.
    readdmulcld.3 $e |- ( ph -> C e. RR ) $.
    $( Real closure of a product whose first factor is a sum, in deduction
       form.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    readdmulcld $p |- ( ph -> ( ( A + B ) x. C ) e. RR ) $=
      ( caddc co readdcld remulcld ) ABCHIDABCEFJGK $.
  $}

  ${
    remulsubcld.1 $e |- ( ph -> A e. RR ) $.
    remulsubcld.2 $e |- ( ph -> B e. RR ) $.
    remulsubcld.3 $e |- ( ph -> C e. RR ) $.
    $( Real closure of a difference whose first term is a product, in deduction
       form.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    remulsubcld $p |- ( ph -> ( ( A x. B ) - C ) e. RR ) $=
      ( cmul co remulcld resubcld ) ABCHIDABCEFJGK $.
  $}

  ${
    resubaddcld.1 $e |- ( ph -> A e. RR ) $.
    resubaddcld.2 $e |- ( ph -> B e. RR ) $.
    resubaddcld.3 $e |- ( ph -> C e. RR ) $.
    $( Real closure of a sum whose first term is a difference, in deduction
       form.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    resubaddcld $p |- ( ph -> ( ( A - B ) + C ) e. RR ) $=
      ( cmin co resubcld readdcld ) ABCHIDABCEFJGK $.
  $}

  ${
    readdsqge0d.1 $e |- ( ph -> A e. RR ) $.
    readdsqge0d.2 $e |- ( ph -> B e. RR ) $.
    $( The square of a sum of real numbers is nonnegative, in deduction form.
       Proof prepared with AI assistance from OpenAI Codex.  (Contributed by
       Owen Orger, 11-Nov-2026.) $)
    readdsqge0d $p |- ( ph -> 0 <_ ( ( A + B ) ^ 2 ) ) $=
      ( caddc co readdcld sqge0d ) ABCFGABCDEHI $.
  $}

  ${
    resubsqcld.1 $e |- ( ph -> A e. RR ) $.
    resubsqcld.2 $e |- ( ph -> B e. RR ) $.
    $( The square of a difference of real numbers is real, in deduction form.
       Proof prepared with AI assistance from OpenAI Codex.  (Contributed by
       Owen Orger, 11-Nov-2026.) $)
    resubsqcld $p |- ( ph -> ( ( A - B ) ^ 2 ) e. RR ) $=
      ( cmin co resubcld resqcld ) ABCFGABCDEHI $.
  $}

  ${
    muladddid.1 $e |- ( ph -> A e. CC ) $.
    muladddid.2 $e |- ( ph -> B e. CC ) $.
    muladddid.3 $e |- ( ph -> C e. CC ) $.
    $( Distribute multiplication over a sum whose first term is a product, in
       deduction form.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    muladddid $p |- ( ph -> ( A x. ( ( B x. C ) + B ) ) = ( ( A x. ( B x. C ) )
      + ( A x. B ) ) ) $=
      ( cmul co mulcld adddid ) ABCDHICEACDFGJFK $.
  $}

  ${
    3letrd.1 $e |- ( ph -> A e. RR ) $.
    3letrd.2 $e |- ( ph -> B e. RR ) $.
    3letrd.3 $e |- ( ph -> C e. RR ) $.
    3letrd.4 $e |- ( ph -> D e. RR ) $.
    3letrd.5 $e |- ( ph -> A <_ B ) $.
    3letrd.6 $e |- ( ph -> B <_ C ) $.
    3letrd.7 $e |- ( ph -> C <_ D ) $.
    $( Transitivity along three consecutive non-strict real inequalities, in
       deduction form.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    3letrd $p |- ( ph -> A <_ D ) $=
      ( letrd ) ABDEFHIABCDFGHJKMLM $.
  $}


  ${
    2muladdrevcomi.1 $e |- A e. CC $.
    2muladdrevcomi.2 $e |- B e. CC $.
    2muladdrevcomi.3 $e |- C e. CC $.
    2muladdrevcomi.4 $e |- D e. CC $.
    $( Reverse the order of two products in a sum and interchange the factors
       within each product.  Proof prepared with AI assistance from OpenAI
       Codex.  (Contributed by Owen Orger, 11-Nov-2026.) $)
    2muladdrevcomi $p |- ( ( A x. B ) + ( C x. D ) ) = ( ( D x. C ) + ( B x. A
      ) ) $=
      ( cmul co caddc mulcli addcomi mulcomi oveq12i eqtri ) ABIJZCDIJZKJRQKJDC
      IJZBAIJZKJQRABEFLCDGHLMRSQTKCDGHNABEFNOP $.
  $}

  ${
    2addmulrevcomi.1 $e |- A e. CC $.
    2addmulrevcomi.2 $e |- B e. CC $.
    2addmulrevcomi.3 $e |- C e. CC $.
    2addmulrevcomi.4 $e |- D e. CC $.
    $( Reverse the order of two sums in a product and interchange the terms
       within each sum.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    2addmulrevcomi $p |- ( ( A + B ) x. ( C + D ) ) = ( ( D + C ) x. ( B + A )
      ) $=
      ( caddc co cmul addcli mulcomi addcomi oveq12i eqtri ) ABIJZCDIJZKJRQKJDC
      IJZBAIJZKJQRABEFLCDGHLMRSQTKCDGHNABEFNOP $.
  $}

  ${
    adddirevcomi.1 $e |- A e. CC $.
    adddirevcomi.2 $e |- B e. CC $.
    adddirevcomi.3 $e |- C e. CC $.
    $( Distribute multiplication over a sum and reverse the resulting summands
       and factors.  Proof prepared with AI assistance from OpenAI Codex.
       (Contributed by Owen Orger, 11-Nov-2026.) $)
    adddirevcomi $p |- ( A x. ( B + C ) ) = ( ( C x. A ) + ( B x. A ) ) $=
      ( caddc co cmul addcomi oveq2i adddii eqtri mulcomi oveq12i ) ABCGHZIHZAC
      IHZABIHZGHZCAIHZBAIHZGHQACBGHZIHTPUCAIBCEFJKACBDFELMRUASUBGACDFNABDENOM
      $.
  $}


  ${
    add2diri.1 $e |- A e. CC $.
    add2diri.2 $e |- B e. CC $.
    add2diri.3 $e |- C e. CC $.
    add2diri.4 $e |- D e. CC $.
    $( Expand a product of two sums, grouping the terms by the second factor.
       Proof prepared with AI assistance from OpenAI Codex.  (Contributed by
       Owen Orger, 11-Nov-2026.) $)
    add2diri $p |- ( ( A + B ) x. ( C + D ) ) = ( ( ( A x. C ) + ( B x. C ) ) +
      ( ( A x. D ) + ( B x. D ) ) ) $=
      ( caddc co cmul addcli adddii adddiri oveq12i eqtri ) ABIJZCDIJKJQCKJZQDK
      JZIJACKJBCKJIJZADKJBDKJIJZIJQCDABEFLGHMRTSUAIABCEFGNABDEFHNOP $.
  $}

$( (End of Owen Orger's mathbox.) $)
