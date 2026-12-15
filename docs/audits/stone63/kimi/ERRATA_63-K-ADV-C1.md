# ERRATA 63-K-ADV-C1 — Revisão do próprio parecer por leitura (fita 63-K-ADV-C1)

**Parecer revisto:** `RELATORIO_63-K-ADV.md`, 34.051 B, SHA-256 `d840ed23bc1ce847143667ecb825accb44512447e8b6b885fdb1c413ae278f96` — **original imutável, preservado** (reconferido nesta passagem: byte-idêntico à cópia `ORIGINAL/` do pacote C1).
**Candidato:** `50dec45890f977c4d75d85f750292b76a330d63c`; pai `57893cf2d46ef7b8c58b569c0cdc87171638f3fa` (v62).
**Pacote:** `PEDRA63_PARA_KIMI_C1.zip`, SHA-256 `eed42e1e47d3c7d239632dd66dab54eaa78a4a9dde9aa36214c69116e95e4a5d`; manifesto conferido (todos os itens OK).
**Data:** 2026-12-16, carimbos em **UTC+8** (horário do sandbox).
**Modalidade:** leitura no papel sobre as cópias do pacote; **sem execução Lean, sem rede, sem scripts recebidos**; nenhuma alteração ao candidato, ao original ou ao repositório.

Marcação: **[1ª leitura]** = o que o parecer original afirmou; **[C1]** = a observação desta errata. Nenhuma das seis frentes encontrou objeção ao candidato — todos os itens são correções de formulação do meu parecer (duas delas factualmente erradas, quatro imprecisas). O veredito **PASS NO ESCOPO é mantido** (§8).

---

## 1. Item 1 — o predicado da v62 (§8 l.158 e §9 l.168 do parecer). **ACEITO.**

**[1ª leitura]** O parecer afirmou: "a v62 provou que `HasLatticeMassGap` **falha** em todo toro" (§8) e "(que falha em todo toro finito, pela v62, e não é recuperado aqui — nem poderia...)" (§9).

**[C1] Verificação.** Releitura de `hasLatticeMassGap_iff` (TorusPeriodicity l.151–157): para os parâmetros fixados, `HasLatticeMassGap μm β χ m ⟺ 0 < m ∧ ∀ x p d k, truncatedCorrelation (loop x p) (loop x p ∘ (translate d)^[k]) = 0` — o quantificador sobre `k : ℕ` cobre **inclusive k = 0** (aí o segundo observável é o primeiro: a condição exige o anulamento da autocorrelação, i.e., variância nula). `not_hasLatticeMassGap_of_variance_pos` (l.194–205): variância positiva de **um** loop do predicado exclui o predicado para todo m, **nessa instância (μm, β, χ, N)** — o próprio cabeçalho do módulo o diz (l.28–30: "in that instance"). O testemunho de `SignWitness` é na instância (lei de sinais, β = 0, χ = signChar, lado ≥ 2): `truncatedCorrelation_sqLoop_self` (l.219–225) dá variância = 1 e `not_hasLatticeMassGap_signs` (l.230–232) refuta o predicado **nessa instância**.

**Teste universal pedido pela coordenação — verificado no papel, a afirmação universal é FALSA:** com `χ ≡ 0`, β = 0, qualquer m > 0: `wilsonLoop (λ _ => 0) U x p = 0` para todo U, x, p (definição de `wilsonLoop` como χ da holonomia); logo todo `truncatedCorrelation` quantificado vale `E[0·0] − E[0]·E[0] = 0`; o lado direito do iff fica satisfeito e o predicado **vale**. Referências: `WilsonLoop.wilsonLoop`, `Translation.truncatedCorrelation` (l.132–135), `TorusPeriodicity.hasLatticeMassGap_iff` (l.151–157). Dedução no papel, sem Lean.

**Formulação corrigida (substitui os dois trechos):** "a v62 provou que `HasLatticeMassGap` falha **na instância-testemunha** (lei de sinais, β = 0, χ = signChar, lado ≥ 2), para todo m — porque o iff exige o anulamento de **todas** as correlações especificadas, inclusive a autocorrelação em k = 0, que nessa instância vale 1 (SignWitness l.219–225; a prova do iff usa os retornos k + jN para forçar o anulamento dado um Cc uniforme — TorusPeriodicity l.158–166). Não é um teorema sobre toda escolha de (μm, β, χ): com χ ≡ 0 o predicado vale." Em §9, "(que falha em todo toro finito...)" passa a "(que **falha na instância-testemunha em todo lado N ≥ 2**, pela v62, e não é recuperado aqui)"; o ponto substantivo sobrevive: `cinf` não reivindica recuperar o predicado, e na instância-testemunha a falha do predicado em todo volume finito coexistiria com o decaimento de `cinf(k)`.

**Distinção pedida (três papéis de k = 0):** (i) na família da Pedra 63, `c_L(0)` = variância do quadrado — objeto definido, **fora** do domínio de `cinf` (k ≥ 1); (ii) na condição de anulação do iff, k = 0 é a exigência de variância nula (o que mata a instância-testemunha); (iii) o domínio k ≥ 1 de `cinf` exclui justamente onde a obstrução vive. O parecer misturou (i) e (ii) ao dizer "k = 0 é satisfeito trivialmente" — frase imprecisa: no **predicado** (quantificador ∃Cc∀k), k = 0 é sempre satisfeito com Cc ≥ |c(0)|; no **iff** (condição de anulação), k = 0 é exigido nulo. São leituras diferentes do mesmo índice.

**"NOT claimed optimal" (§8 l.155): ACEITO.** [1ª leitura] "o cabeçalho da v62 já declarava a não-optimalidade de k−1". [C1] O cabeçalho (ShiftedSquareSeparation l.34–36) diz "it is NOT claimed optimal" — **ausência de reivindicação de optimalidade, não prova de subotimalidade**. A subotimalidade efetiva (o parâmetro ótimo é n = k para 1 ≤ k, 2k ≤ N, com k−1 uma unidade abaixo) foi estabelecida **no papel pela auditoria 62-K-ADV** (§4.6/F-1 e errata 62-C1), não pelo cabeçalho. Formulação corrigida: "taxa em k−1, que o cabeçalho da v62 não reivindica ótima e que a auditoria 62-K-ADV mostrou uma unidade abaixo do ótimo (n = k) no papel; aqui é herdada como está".

**Impacto:** nenhum sobre o candidato ou o veredito; correção de atribuição e de alcance (per-instance, não universal) de duas frases do parecer.

## 2. Item 2 — sequência inteira, cauda e diagonal (§8 do parecer). **ACEITO.**

**[1ª leitura]** "a diagonal `k = L` nunca é visitada (...) a volta inteira (...) ocorre num único índice inicial `L = k`".

**[C1] Verificação.** Duas incorreções. (a) A diagonal **é** visitada: `cseq n = c_{n+1}(k)`, e `L = k` ocorre em `n = k−1`. (b) Os retornos não são um único índice: por `translate_iterate_self` (TorusPeriodicity l.115–118, `(translate d)^[L] = id`), `c_L(k) = c_L(k mod L)`; sempre que **L divide k** há retorno à variância — para k = 6: L ∈ {1, 2, 3, 6} (L = 1 retorna para todo k). Todos esses lados satisfazem L ≤ k < 2k, logo estão no segmento inicial da sequência. **É a cauda L ≥ 2k que exclui voltas completas** (L ≥ 2k > k ⟹ k mod L = k ≠ 0), e é só a cauda que a prova de Cauchy e o limite veem — termos iniciais em número finito são irrelevantes para ambos. Formulação corrigida: "os retornos à variância ocorrem nos lados L | k (finitos, todos ≤ k); a cauda L ≥ 2k, que é a que o argumento usa, está livre deles".

**Distinção de limiares (registrada como parte da correção):** o `max (4R+3, 2k)` de `cauchySeq_cseq` (V l.88) limita os **índices** n da sequência (para que os lados m+1, n+1 cumpram as hipóteses do passo seguinte); a estimativa de `abs_c_sub_c_le_uniform` (IV l.479–483) é sobre **lados** M ≤ N com 4R+3 ≤ M, e vale **simultaneamente** para todo k com 1 ≤ k ∧ 2k ≤ M — simultaneidade que **admite k variável dentro da janela**, sem ser uniformidade irrestrita em k (o domínio muda com M; para k fixo fora da janela não há estimativa). D3 (V l.121–131) fixa M e k e toma o limite no índice. O parecer já separava "cota independente de k na janela" de "convergência uniforme em todo k"; fica agora explícito que a janela admite k variável — é uma uniformidade **com domínio móvel**, não um Cauchy uniforme.

### Teste de controle da coordenação — **VERIFICADO no papel, fecha completo** (nota atribuída à coordenação, conferida elo a elo; sem Lean)

Fixados: lei de sinais (`signLaw` = ½δ₁ + ½δ₋₁ sobre ℤˣ, probabilidade), β = 0, χ = signChar, M ≥ 2, N = 2M, k = M nos dois lados.

- **Lado M:** `τ^[M] = id` por `translate_iterate_self` (TorusPeriodicity l.115–118). Logo o segundo observável de `c` é o primeiro, e `c_M(M) = truncatedCorrelation (F o) (F o)`. Identificação (IV l.71–98, III): `F signChar o U = wilsonLoop signChar U o sqLoop` (`facePath d0 d1 = sqLoop` por rfl, IV l.87). Com 2 ≤ M, `truncatedCorrelation_sqLoop_self` (SignWitness l.219–225, via `gibbsExpectation_sqLoop_sq` = 1 e `gibbsExpectation_sqLoop_zero` = 0) dá **c_M(M) = 1**.
- **Lado 2M:** 0 < M < 2M. `sqSupport_disjoint` (ShiftedSquareSeparation l.313–325, hipóteses 0 < k < N — satisfeitas) dá `Disjoint (sqSupport o) (sqSupport (sqShift o M))`, i.e., o segundo suporte está **contido no complemento** do primeiro. `f = F signChar o` depende de `sqSupport o` (`dependsOnlyOn_sqLoop`, l.162); `g = F signChar o ∘ τ^[M]` depende de `sqSupport (sqShift o M)` (`dependsOnlyOn_sqLoop_translate`, l.174–179) e portanto, por `dependsOnlyOn_mono` (WilsonDisjointBeta0 l.41–49), de `(sqSupport o)ᶜ`. Mensurabilidade: `measurable_signChar` (SignWitness l.88) + `measurable_wilsonLoop`; para g, via `wilsonLoop_sqLoop_translate_iterate` (l.153–156) g se identifica ao loop no sítio deslocado, mensurável pelo mesmo lema (uso também visto no fim da prova da v62, l.398–409). Então `truncatedCorrelation_zero_beta_zero` (Beta0 l.150–155, com `gibbsExpectation_zero` reduzindo a expectativa a β = 0 à integral na medida produto) dá **c_{2M}(M) = 0 exatamente**. (Não identifiquei `pathLinkSet` com `sqSupport` em ponto nenhum — toda a dependência passa por `sqSupport`, como no candidato.)
- **Conclusão:** `|c_M(M) − c_{2M}(M)| = 1` com M ≥ 2 arbitrário; a diagonal viola `2k ≤ M` no lado menor (2M ≤ M é falso). **É um contraexemplo à universalização para a classe** — não basta dizer que a hipótese falhou: a afirmação "∀ k, |c_M(k) − c_N(k)| ≤ K·E(R)" (ou Cauchy uniforme em k) é **falsa** para essa família de parâmetros; a janela `2k ≤ M` é **essencial**, não um artefato da rota.

**Impacto:** além de corrigir as duas frases factuais, o teste de controle **reforça** a avaliação do candidato (a restrição é necessária) e endurece meu §8: onde escrevi "a rota não o sustenta" sobre a troca ilegítima de quantificadores, o correto é "a universalização é falsa (contraexemplo acima); o enunciado real a evita fixando k". Nenhuma objeção ao candidato: o contraexemplo vive fora do domínio enunciado por IV/V.

## 3. Item 3 — transporte e medida (§2, §4 ponto 6, §6 ponto 4 do parecer). **ACEITO.**

**[1ª leitura]** (§2) "todos os integrandos do transporte são limitados em espaço de probabilidade, logo genuinamente integráveis (as igualdades (...) não são `0 = 0` por não-integrabilidade)"; (§4.6) "integráveis de verdade"; (§6.4) "produto de Haar + ação de Wilson".

**[C1] Verificação e correções.**

(a) **Integrabilidade.** A assinatura de `activityRestrictedExpectation_transport` (I l.764–773) exige `M ≤ N`, `Good W`, o acordo dos observáveis na janela e o suporte — **sem** `Measurable χ`, **sem** `0 ≤ β`, **sem** `β ≤ 1/40000`. O lema abstrato A.0 (l.83–158) recebe a dependência/injetividade como hipóteses e iguala integrais de Bochner **totalizadas** (Mathlib define a integral de função não-integrável como 0; a divisão também é totalizada). "Limitado sobre probabilidade" **não dispensa mensurabilidade**: com `|χ| ≤ 1` e β ≥ 0 a atividade fica em `[e^{−2β}−1, 0]`, mas sem `Measurable χ` os integrandos podem ser não-mensuráveis e a igualdade permanece verdadeira como identidade **formal** entre valores totalizados. Formulação corrigida: "o transporte é uma igualdade formal incondicional; a leitura analítica (integrais genuínas de quantidades finitas) aplica-se aos observáveis **efetivamente usados** nos módulos III/IV — `sqLoop`, `H`, com `Measurable χ` e `|χ| ≤ 1` — onde `measurable_blockActivity` (I l.665–669, que **exige** `mχ`) + limitação dão integrabilidade de verdade. Não afirmo degeneração em nenhum caso: para os observáveis usados, as integrais são genuínas". A não-nulidade do denominador **não** decorre da identidade (minha formulação original não o afirmava, mas registro explicitamente): é o lema da base `activityRestrictedPolymerGas_pos` sob as hipóteses de regime, exigido onde a razão é **consumida** (lema v61), não onde é **transportada**.

(b) **"Produto de Haar" — errado, corrigido.** `μm` é uma medida de probabilidade **arbitrária** com as instâncias indicadas (`SigmaFinite`, `IsProbabilityMeasure`) — não se supõe Haar. A simetria usada é por **permutação das ligações**: `translateEquiv = MeasurableEquiv.piCongrLeft (linkShift d).symm` e `measurePreserving_translate` via `measurePreserving_piCongrLeft` (Translation l.80–101) — reindexação da medida produto, **sem** invariância por multiplicação no grupo. (A invariância da ação de Wilson é por reindexação da soma de plaquetas.) A lei de sinais da testemunha, aliás, nem sequer ilustraria o caso geral: o ponto é que nenhuma propriedade de Haar é hipótese em lugar nenhum da cadeia.

**Impacto:** nenhum sobre o candidato; a cadeia de igualdades usada em III/IV permanece analiticamente genuína nos observáveis efetivos. Correção de uma generalização indevida e de um rótulo errado.

## 4. Item 4 — janela e profundidade (§4 pontos 1 e 5, §5 ponto 4 do parecer). **ACEITO.**

**[1ª leitura]** (§2 e §4.5) "as quatro origens de elos"; "o suporte exige as quatro origens dentro"; (§4.1) "Hipótese decisiva: Good"; (§5.4) "a fórmula B = 2R + max 1 k é **forçada**".

**[C1] Correções.**

(a) **Elos, não origens.** `W` é Finset de **elos**; `faces W` exige `plaqLinkSet p ⊆ W` — quatro **elos** `{(x,μ), (shift x μ,ν), (shift x ν,μ), (x,ν)}` (PlaquetteConnectivity l.40–43) com **até três origens distintas** (`x` aparece duas vezes; cf. `origin_of_mem_sq`, módulo II l.189–196, com três casos). "Quatro origens" está errado. E "testar origens" só basta para `boxW`, porque a pertinência `ℓ ∈ boxW B ⟺ InBox B ℓ.1` é **definida** pela origem (módulo II l.59–66); numa janela arbitrária a pertinência é do elo inteiro.

(b) **NoWrap: suficiente, não necessário.** `castSite_shift` (I l.206) **pede** NoWrap — é condição suficiente da rota. Não é necessária: para `M = N` o cast é a identidade e a comutação é trivial; e para um deslocamento numa direção que fica abaixo da costura, a condição naquela coordenada é dispensável. Minha "hipótese decisiva" permanece correta **como hipótese decisiva desta rota** (o pullback de `faces_WN_eq_image` a usa em todas as direções da plaqueta), com a qualificação registrada: suficiência, não necessidade.

(c) **"Forçada" → "escolha mínima da rota".** Os testes de profundidade dão **desigualdades**: no primeiro quadrado, `d B (R+1) = min (R+2) (B−R) ≥ R+1` exige `B ≥ 2R+1`; no segundo, `d B (R+k) ≥ R+1` exige `B+1−(R+k) ≥ R+1`, i.e., `B ≥ 2R+k`. Logo `B = 2R + max 1 k` é a **menor largura que atende aos dois testes desta rota** (com os passos unitários) — qualquer B maior também serve. Não é a única largura possível, e nada aqui é uma afirmação de ótimo geométrico ou físico. "Não há folga escondida" permanece verdade no sentido aritmético (a desigualdade é justa), mas "forçada" inflava o alcance.

**Impacto:** nenhum sobre o candidato; precisões de linguagem geométrica.

## 5. Item 5 — interseção dos suportes (§7 do parecer). **ACEITO.**

**[1ª leitura]** "Cardinalidades 4 e 8 honestas (união sem disjunção — os dois quadrados **podem compartilhar elos quando k é pequeno**, e a cota não usa que não compartilham)".

**[C1] Verificação.** O majorante 8 de fato não precisa de disjunção (`supportLinkFinset_union_card_le`). Mas o parêntese é **falso no domínio de comparação**: `1 ≤ k` e `2R+k+2 ≤ M` dão `0 < k < M` (k ≤ M−2R−2 < M) e `0 < k < N`; então `sqSupport_disjoint` (v62, hipóteses 0 < k < lado) aplica-se nos dois volumes: os suportes estão em planos de coordenada-2 distintos (`R` vs `R+k`, sem dobra pois `R+k ≤ B < M`), **disjuntos inclusive para k = 1**. Logo, **dentro do domínio, a cardinalidade da união é exatamente 8**; compartilhamento só ocorre em k = 0 ou em volta completa (lado | k), fora do domínio. Formulação corrigida: "cardinalidades 4 e 8 honestas; a rota (cota da união) não usa disjunção, e dentro do domínio de comparação os suportes são de fato disjuntos (planos distintos), de modo que o 8 é exato aí; fora do domínio (k = 0, volta inteira) o majorante 8 continua válido".

**Impacto:** nenhum sobre a cota ou o veredito — a correção **melhora** o quadro (8 exato no domínio) sem alterar a derivação.

## 6. Item 6 — O2 e O3 (§10 do parecer). **ACEITO.**

**O2 → conjectura não testada.** [1ª leitura] "`hw2` (...) não parece carregar peso (...) Provável sobra defensiva." [C1] `hw2` consta expressamente de **duas** listas `simp only` (IV l.283: `simp only [hv, hw, hw2]`; l.288–289: `simp only [hv1, hv, hw, hw2]`). Sem execução Lean, nem a indispensabilidade nem a redundância podem ser estabelecidas — o `simp` pode ou não fechar os objetivos sem esse fato. Formulação corrigida: "**conjectura não testada**: `hw2` é passado a duas listas `simp only`; se é carga útil ou sobra, só a elaboração diria. Sem impacto declarável."

**O3 → aritmética corrigida.** [1ª leitura] "o conteúdo começa em `R ≥ 1`". [C1] Há duas noções a separar: (i) a **separação** deixa de ser vacua em R ≥ 1 (n = 1 é automático: `1 ≤ length+1` sempre; n ≥ 2 discrimina comprimentos); (ii) a **cota** só melhora o trivial 2 mais tarde. Aritmética da coordenação **conferida** (papel, não Lean): K = 4·e^{64/113} + 8·e^{32/113} ≈ 17,666; E(R) = e^{−(R+1)/2}; K·E(3) ≈ 2,39 > 2; K·E(4) ≈ 1,45 < 2. **O primeiro R natural cuja cota melhora o trivial 2 é 4, não 1.** (Meu `K·e^{−1/2} ≈ 10,7` para R = 0 estava correto: ≈ 10,72.) Formulação corrigida: "em R = 0 a separação é vacua e a cota (≈ 10,7) não morde; a separação ganha conteúdo em R ≥ 1; a cota passa a melhorar o trivial |c_M − c_N| ≤ 2 a partir de **R = 4** (K·E(3) ≈ 2,39; K·E(4) ≈ 1,45)".

**Impacto:** nenhum sobre o candidato; O2 e O3 ficam corretamente calibrados.

---

## 7. Síntese das aceitações e divergências

| Item | Disposição | Natureza |
|---|---|---|
| 1 (predicado v62) | Aceito integralmente | Duas frases universais → per-instance; teste χ ≡ 0 verificado (predicado **vale**); atribuição da subotimalidade corrigida |
| 2 (cauda/diagonal) | Aceito integralmente | "Nunca visitada"/"único índice" errados; retornos em L \| k; cauda L ≥ 2k é o mecanismo |
| 2 (teste de controle) | **Verificado, fecha completo** | Contraexemplo à universalização: c_M(M) = 1, c_{2M}(M) = 0, erro 1, M arbitrário — nota da coordenação conferida elo a elo |
| 3 (transporte/medida) | Aceito integralmente | Igualdade formal vs caso analítico; mensurabilidade não dispensada; "Haar" → probabilidade arbitrária + permutação de elos |
| 4 (janela/profundidade) | Aceito integralmente | Elos ≠ origens (três, não quatro); NoWrap suficiente; B mínimo da rota, não forçado |
| 5 (suportes) | Aceito integralmente | No domínio os suportes são disjuntos (8 exato); meu parêntese era falso no domínio |
| 6 (O2/O3) | Aceito integralmente | O2 → conjectura não testada; O3 → primeiro R que melhora 2 é 4 (aritmética conferida) |

Nenhuma divergência a fundamentar: após verificação independente nos fontes fornecidos, concordo com os seis itens.

## 8. Veredito após o exame, modalidade e limitações

**Veredito do parecer revisto: MANTIDO — PASS NO ESCOPO para o candidato `50dec45890f977c4d75d85f750292b76a330d63c`.** Os seis itens corrigem o meu texto (duas afirmações factuais erradas — §8 l.158 "nunca é visitada/único índice" e §7 "podem compartilhar elos"; quatro imprecisões de alcance ou atribuição — itens 1, 3, 4, 6) e nenhum aponta defeito no candidato. O teste de controle da coordenação, verificado por mim no papel sem elos pendentes, mostra que a restrição `2k ≤ M` é essencial — a universalização que o candidato evita é de fato falsa — o que **reforça** o desenho auditado.

**Modalidade e limitações:** revisão do próprio parecer por leitura no papel, sobre as cópias do pacote C1; sem execução Lean (instâncias, `simp`, `omega` e `#print axioms` permanecem confiança de compilação — inclusive na verificação do teste de controle, cuja cadeia de lemas foi conferida nos enunciados, não elaborada); sem rede; a assinatura SSH do commit segue não verificada (L3); a base v62 é tomada como já auditada, com interfaces relidas nos pontos citados. Esta errata não reabre a custódia (reconferida: manifesto OK, original byte-idêntico) nem autoriza nova auditoria, 63-P ou Pedra 64.

Bytes e SHA-256 desta errata constam **fora** dela, na mensagem de entrega.

**HARD STOP.**
