# RELATÓRIO 66-K-ADV — Revisão adversarial da Pedra 66

**Fita:** 66-K-ADV — "Onde a reposição de Wilson poderia falhar?" (raiz do pacote PEDRA66_PARA_KIMI.zip)
**Alvo C:** `74a4ed7325f6dee9fdf504b55064fd99360def15`
**Pai S:** `eb0a3d86b65997e0971ceb4255003e9e7c29ba49` (zenodo-v65; conteúdo = C65 auditado + 3 correções documentais que coincidem com a ERRATA 65-C1, verificado blob a blob na custódia)
**Emissão:** 2026-12-19, ~14:20 UTC (relógio do sandbox, UTC+8: 22:20; o commit é datado 2026-12-19 10:39:24 +0000, autor Claude, assinatura SSH presente e **não autenticada**)
**Revisor:** Kimi (Moonshot AI), instância de auditoria adversarial; a versão exata do modelo não é exposta pelo ambiente
**Acesso anterior:** Pedras 58–65 auditadas nesta campanha; RELATORIO_64/65 e ERRATA_64-C1/65-C1 entregues; conhecimento das fitas anteriores
**Limitações declaradas:** **sem toolchain Lean no sandbox — nenhuma execução Lean, nenhuma saída de `#print axioms` inspecionada**; a presença dos 272 comandos `#print axioms` foi contada textualmente, não executada. As verificações numéricas citadas (colisões de faces, massas do modelo de sinais) são aritmética em Python fora do Lean, sobre as definições lidas; não substituem elaboração. O construtor e a QA1 não foram consultados.

## Custódia (retomada da sessão anterior, verificações concluídas antes da leitura)

Manifesto SHA-256 38/38; CRC do ZIP íntegro; reconstrução git por `index-pack` + bundle (`bundle verify`/`bundle unbundle`); pai único confirmado; seis recomputações de árvore em Python conferidas contra `git rev-parse` (raiz, Phase3, LatticeGauge de S e de C) com nomes base nos objetos de subárvore; diff byte-idêntico ao anexado (`--full-index`), numstat +3128/−1; seis acréscimos 100644 + `lakefile.lean` M; inventário 353→359; 140 módulos anteriores intactos; `.github` idêntico; `fsck --full` limpo; FONTES (7) e LEITURA (6+18) conferidos; `lake-manifest.json` inalterado desde a Pedra 58 (SHA-256 `c376bbe9…1227`; pin Mathlib `9837ca9d…`). Objeto conforme; não divergiu.

## Método

Os seis módulos novos foram lidos **inteiros**, na ordem de dependência: I `WilsonIncidentGeometry.lean` (523), II `WilsonProductResampling.lean` (405), III `WilsonSingleLinkLaw.lean` (518), IV `WilsonSignResponse.lean` (590), V `WilsonBlockLaw.lean` (626), VI `WilsonDLRSpec.lean` (465) — 3127 linhas, até o último comando. As interfaces da base/v65 foram verificadas **no ponto de uso** (lista não exaustiva): `Basic.plaquette` (ordem da palavra), `plaqLinkSet` (PlaquetteConnectivity l.40), `plaquettesUsingLink`/`mem_plaquettesUsingLink` (LocalGeometry l.231/235), `admissiblePlaquettes`/`localPlaquetteAction`/`wilsonAction_eq_sum_localPlaquetteAction` (PlaquetteActivity l.38/43/56), `InBoxZ`/`modFin`/`modFin_val`/`qSite`/`qLink`/`per`/`qSite_add_e`/`exists_box`/`pull`/`A`/`Aseq` (LocalObservableDomain), `gibbsWeight`/`gibbsWeight_pos`/`gibbsWeight_le_one` (Gibbs), `configMeasure`/`gibbsExpectation`/`realZ` (Expectation), `Regime` (LocalWindowMarginals l.190, campos hβ/mχ/hχabs/hsmall), `IsLocal`/`DependsOnlyOnZ` (LocalObservableDomain l.59/55), `IsLocal.mul` (LocalExpectationLimit l.87), `ind`/`isLocal_ind`/`ind_of_mem`/`ind_of_not_mem`/`ind_nonneg`/`ind_univ`/`measurable_ind` (LocalEventProbability), `integrable_of_isLocal` (LocalIntegralRepresentation l.221), `tendsto_Aseq` (LocalExpectationLimit l.170), `integral_eq_ω` (LocalIntegralRepresentation l.268), `HasLocalLaw` (LocalInfiniteMeasure l.56, definição por valores em eventos locais), `HasLocalLaw.isProbabilityMeasure` (l.69), `HasLocalLaw.unique` (l.74, via `projectiveLimit_unique`), `muInf`/`hasLocalLaw_muInf` (l.106/108, sob `[StandardBorelSpace G]`), `lam`/`hasLocalLaw_lam_of_code`/`Code` (LocalMeasureExtension l.180 / LocalInfiniteMeasure l.83 / LocalCoverCompactness l.51), `signLaw`/`signChar`/`measurable_signChar`/`abs_signChar_le` (SignWitness l.67/75/88/85) e as instâncias escopadas de `ℤˣ`. Contagens: **272 declarações, 272 linhas `#print axioms`** (42+31+47+58+57+37, casando com o anunciado no commit); higiene textual limpa: sem `sorry`, sem `native_decide`, sem `set_option`, sem silenciamento de linter, sem axiomas de projeto; `decide` aparece (IV, V) — verificação pelo kernel, permitida.

---

## Eixo 1 — Geometria de incidência e a identidade de ação

**Veredito: PASS NO ESCOPO.**

- **Ordem da palavra.** `word p U = U (p.1, p.2.1) * U (p.1+e a, p.2.2) * (U (p.1+e b, p.2.1))⁻¹ * (U (p.1, p.2.2))⁻¹` (I, l.60–61) coincide **termo a termo** com `Basic.plaquette` (Basic.lean l.40–42: `U (x,μ) * U (shift x μ,ν) * (U (shift x ν,μ))⁻¹ * (U (x,ν))⁻¹`). A ponte é `word_per` (I, l.295), que usa `qSite_add_e` (LocalObservableDomain l.158) duas vezes e vale para **todo** L, sem injetividade. Fatores não comutativos mantidos: em I–III, V–VI o grupo `G` é geral (nenhuma comutatividade usada); só IV instancia `ℤˣ` (abeliano), onde `word_update_sign` (IV, l.87) reescreve a palavra como `u * word …` legitimamente.
- **Admissibilidade.** `Adm p := p.2.1.val < p.2.2.val` (I, l.53) = filtro de `admissiblePlaquettes` (PlaquetteActivity l.38–41) — exatamente os somandos de `wilsonAction`. Tentativa: incluir faces não admissíveis (μ ≥ ν) — esbarra em `image_toTorus`/`toTorus_adm` (I, l.304), que precisam casar com o conjunto de somandos; o candidato não as inclui.
- **Seis faces por elo.** `pairFaces` (I, l.101) cobre ℓ nos dois papéis (direto numa face, invertido na outra); `card_incident = 6` (I, l.236) via `pairFaces_card` (usa `e_ne_zero`, I l.111) e `pairFaces_disjoint` (I, l.210; os pares de direções determinam j). Tentativa: colapsar as duas faces do par numa só — esbarra em `shift_ne_self` (I, l.320) exigir L ≥ 2 e em `pairFaces_disjoint` separar direções; sem as duas, `toTorus_surj` (I, l.381) não atingiria as duas classes de `plaqLinkSet`.
- **Identificações L=2 e L=1.** `toTorus_injOn` (I, l.341) vale para **2 ≤ L**: os casos cruzados (face baseada em x contra face baseada em x−e_j com o mesmo par de direções) morrem em `shift_ne_self`. Verificação numérica: em L=2 a imagem de `incident ℓ` tem 6 elementos e iguala `plaquettesUsingLink` (6). Em **L=1**, `shift = id` e a injetividade falha concretamente: as faces `(x,(a,j))` e `(x−e_j,(a,j))` têm a mesma imagem; a imagem colapsa 6→3, e `plaquettesUsingLink` em L=1 também tem 3 elementos (pois `plaqLinkSet` colapsa para 2 elos distintos) — sobrejetividade preservada, injetividade destruída. A hipótese `2 ≤ L` de `wilsonAction_update_sub` (I, l.446) é exatamente a barreira; sem ela, `Finset.sum_image` (I, l.~470) não se justifica.
- **Variação da ação: igualdade vs. diferença.** O enunciado provado (I, l.446–476) é uma igualdade **entre diferenças**: `wilsonAction χ (V[qℓ←g]) − wilsonAction χ V = Hloc χ ℓ (per V') − Hloc χ ℓ (per V)` — não uma igualdade de valores absolutos nem de ações. A prova: decomposição `wilsonAction_eq_sum_localPlaquetteAction`, split em `plaquettesUsingLink` + complementar (faces inalteradas por `localPlaquetteAction_update_of_not_mem`, I l.434), parte incidente via `Finset.sum_image (toTorus_injOn hL ℓ)` + `h_per`, fecho por `ring`. Tentativa: promover a "igualdade de ações" — falsa já no modelo de sinais (a ação muda; o que se conserva é `aW·w`, III l.293). O candidato enuncia a forma correta.
- **Cardinalidades incident/star/vizinhos.** `card_incident = 6` é teorema. **`|star ℓ| = 19` e `|nbr ℓ| = 18` aparecem apenas em docstrings** (I, l.109: "19 links"; IV, l.11 e l.19: "18 neighbouring links"). A aritmética é correta (6 faces × 3 elos não-ℓ + ℓ = 19; elos não-ℓ de faces incidentes distintas são disjuntos dois a dois, por análise de casos sobre as 4 posições; 19−1 = 18), mas **não há `card_star` nem `card_nbr` formalizados** — e nenhum teorema os usa (`d_of_Bev_plus` usa `card_incident`, não a cardinalidade de `nbr`). **Classificação: imprecisão de redação sem consequência (números corretos, não formalizados); nenhuma correção necessária.** Opcional: apagar os números dos cabeçalhos ou formalizar `card_star`.

## Eixo 2 — Reamostragem por produto

**Veredito: PASS NO ESCOPO.**

- **`updF` em índices coincidentes.** A definição (II, l.47–48) usa `Classical.choose` sobre `∃ i, e i = x`: com `e i = e j`, i ≠ j, o valor reposto em `e i` é `g (choose …)` — arbitrário entre `g i` e `g j`. Todos os lemas de valor exigem injetividade: `updF_apply_of_injective` (II, l.51).
- **Alternativa perigosa: suprimir a injetividade em `updF_preimage_pi` (II, l.120).** A identidade de conjuntos é **falsa** sem ela. Menor contraexemplo: `X = Unit`, `ι = Fin 2`, `e = fun _ => ()`, `G = ℤˣ`, `s () = {1}`, e `g` com `g 0 = 1`, `g 1 = −1`. O lado esquerdo (preimagem real de `updF`) testa apenas `g (choose …)`; o lado direito anunciado exige `g i ∈ {1}` **para os dois** i. Sob `piLaw signLaw (Fin 2)` as massas divergem: 1/2 vs 1/4. O passo exato que barra a generalização: a reescrita do segundo fator em `updF_preimage_pi` (l.134–135 e l.138–140), que usa `updF_apply_of_injective`, e o `Finset.prod_image` (l.167) em `measurePreserving_updF`, que usa `he` para reindexar o produto pelo range.
- **Onde a injetividade é usada:** II l.51 (valor), l.120 (preimagem, ambas as direções), l.147 (preservação, via preimagem), l.171 (integral, via preservação), l.354–369 (`per_updF_eq`: `hq_inj` derivada por `qLink_injOn_box`, e o valor em `l = e i`); VI l.302–336 (`updF_updF_of_subset`, `P_P_of_subset`: injetividade de `j` derivada da de `e`). **Bloco vazio:** `ι` vazio ⇒ `range e = ∅`, `updF e U g = U`, `piLaw` sobre índice vazio é a probabilidade trivial; `P e f = f` e todos os enunciados degeneram corretamente.
- **Preservação da lei produto ≠ invariância de Haar.** `measurePreserving_updF` (II, l.147) transporta `(π μm) ⊗ (piLaw μm ι)` para `π μm` — mesma `μm` dos dois lados; nenhuma invariância por translação de `μm` é usada ou concluída. **Lei de referência assimétrica** (repor por ν ≠ μm): daria o produto com ν no range, ≠ medida original — não enunciado; o cabeçalho (II, l.29) declara que só a lei base entra.
- **Teste de borda da caixa, incluindo coordenadas negativas.** `modFin_injOn` (II, l.315): `|z|,|z'| ≤ d`, `z ≡ z' (mod L)`, `2d+1 ≤ L` ⇒ `z = z'`; a borda `z = d, z' = −d` dá `|z−z'| = 2d < 2d+1 ≤ L` ✓, e `Int.eq_zero_of_abs_lt_dvd` fecha. A alternativa `L = 2d` falha na borda: `−d ≡ d (mod 2d)` com `−d ≠ d` — o limiar `2d+1` é exato. `per_updF_eq` (II, l.354) exige `l` e todos os `e i` na caixa e injetividade; a direção fora do range usa `qLink_injOn_box` (l.343) para impedir `qLink L l ∈ range (qLink L ∘ e)` quando `l ∉ range e` (l.367–369).

## Eixo 3 — Peso de Wilson e a lei de um elo

**Veredito: PASS NO ESCOPO.**

- **Pesos com sinais explícitos.** `aW = exp (β·Hloc)`, `bW = exp (−β·Hloc)` (III, l.100–102); `aW_mul_bW = 1` (l.105). O passo de volume finito `aW_gibbsWeight_update` (III, l.293): `aW(per V')·w(V') = aW(per V)·w(V)` ⟺ `S(V') − S(V) = Hloc(per V') − Hloc(per V)` — exatamente `wilsonAction_update_sub` (I, l.446), consumido por `linear_combination (-β) * this`. Como `gibbsWeight = exp (−β·S)` (Gibbs.lean l.18), os sinais fecham: o peso da configuração atualizada carrega `exp (−β·ΔHloc)` e o fator `aW` compensa com `exp (+β·Hloc')` contra `exp (+β·Hloc)`. Tentativa: trocar o sinal de `aW` (usar `bW` na compensação) — destrói a identidade já no modelo de sinais com V trivial e um flip (peso pós-update `e^{−2β}` vs. compensação `e^{+βH}`); o candidato tem a orientação certa.
- **Passo funcional ao núcleo normalizado.** `K ℓ f = P (bW·f) / Z ℓ` (III, l.182), `Z ℓ = P bW` (l.155). **Divisão por zero:** barrada por `Z_pos` (l.173) ← `exp_neg_le_Z` (l.166) ← `exp_neg_le_bW` (l.124), que precisa de **as duas** hipóteses do Regime: `|χ| ≤ 1` (para `Hloc ≤ 12`) e `0 ≤ β` (para o sinal do expoente). A alternativa "β < 0" quebra `exp_neg_le_bW`; a alternativa "Z pode ser 0, definir K por casos" é desnecessária — `Z ≥ exp(−12β) > 0` em todo o regime.
- **Suporte crescente no limite.** Os suportes `star ℓ ∪ s`, `(s ∪ star ℓ).erase ℓ` permanecem finitos; `integral_aW_mul_eq` (III, l.375) tira `d` de `exists_box (insert ℓ s)` e iguala as médias para `n ≥ 2d+1`. Ponto sutil verificado: **o suporte de `aW` (`star ℓ`) não precisa estar na caixa** — `aW_gibbsWeight_update` vale para todo `L ≥ 2` sem caixa, e `per_updF_eq` só é aplicado aos elos de `s` (III, l.314–321). A hipótese de caixa incide sobre `ℓ` e `s`, exatamente onde a coincidência de janelas é usada.
- **Função não limitada / troca de integrabilidade.** Só se enuncia para `IsLocal f s C` (limitada); a troca de ordem é `integral_updF` (II, l.171) com `Integrable` explícito (II, l.176–180) + `integral_prod`; `A_aW_mul_eq` (III, l.327) fornece mensurabilidade e cota `exp(12β)·C` do integrando (l.334–345).
- **Solução das leis locais vs. existência via código vs. Borel padrão:** três teoremas distintos — `integral_eq_integral_K` (III, l.395: qualquer `μ` com `HasLocalLaw`), `integral_muInf_eq_integral_K` (l.459: `[StandardBorelSpace G]`, medida `muInf` da 65), `integral_lam_eq_integral_K` (l.465: `Code G` explícito, medida `lam`). Nenhuma confusão entre as rotas; o algoritmo de D (`integral_eq_integral_K`, l.395–427) aplica C a `bW·f` e a `bW·Kf` e usa `P_mul_left` com `K_update` (K não lê ℓ) — `P (bW·Kf) = K·Z = P (bW·f)` via `div_mul_cancel₀` com `Z_pos`. Verificado passo a passo.

## Eixo 4 — O modelo de dois sinais

**Veredito: PASS NO ESCOPO.**

- **Probabilidade condicional independente a partir das energias.** `K_ind_eq_pK` (IV, l.223): com `Hp = Hloc (U[ℓ←1])`, `Hm = Hloc (U[ℓ←−1])`, o numerador é `exp(−βHp)/2` (o ramo `u = −1` zera o indicador) e `Z = (exp(−βHp) + exp(−βHm))/2`; a razão é `1/(1 + exp(−β(Hm−Hp))) = pK β d` com `d = Hm − Hp` (l.139), via `field_simp` com `exp_pos`. Sinais conferidos.
- **Regra com face omitida passa em β=0.** `pK_beta_zero` (l.162): `pK 0 d = 1/2` para todo d; `beta_zero_blind` (l.491): ambas as massas condicionais são `1/2 · μ(B)`. Uma regra que omite uma face (d' = 10 em vez de 12) prediz o mesmo 1/2 e **não é detectável** em β=0 — declarado e provado; a detecção exige `0 < β` via `pK_injective` (l.189; `mul_left_cancel₀ (neg_ne_zero.mpr hβ.ne')`).
- **O passo exato em que a diferença pontual vira detectável na medida:** `detect_in_measure` (l.481) cancela `μ(B₊)` dos dois lados por `mul_right_cancel₀` com `(measure_Bev_pos …).ne'` — sem positividade do evento de condicionamento, a igualdade de massas seria vazia. A positividade vem de `integral_ind_prescribed_ge` (l.410): indução que remove um elo por vez (`integral_mul_eq_integral_mul_K` com `hnot : ℓ' ∉ t`), cada fator `≥ exp(−12β)/2` (`K_ind_single_ge`, l.384: exatamente um ramo do `if` é selecionado pela prescrição; denominador `Z ≤ 1`). **Massa do evento de condicionamento no extremo positivo do regime:** `measure_Bev_pos` cobre todo `0 ≤ β ≤ 1/40000`, e `duck_at_regime_edge` (l.525) instancia em `β = 1/40000` exato com `0 < β` por `norm_num`.
- **`detect_in_measure` vs. `detect_pointwise`:** teoremas separados (l.481 e l.197) — pontual (função injetiva) e em medida (massa positiva), sem confusão.
- **Alegações excessivas:** cabeçalho (l.33–38) nega influências individuais dos 18 vizinhos, simetria de vértice, outros grupos e `β > 1/40000`; declara que 12/−12/10 são campos locais, não probabilidades. A tentativa "condicionar num vizinho só" esbarra em `measure_A_inter_Bev` exigir `d` constante no evento inteiro (l.320, hipótese `hd`) — nos eventos de um vizinho, `d` não é constante. O "18" não é formalizado (v. Eixo 1) — redação, sem uso.

## Eixo 5 — A lei do bloco

**Veredito: PASS NO ESCOPO.**

- **Bloco sobreposto mínimo.** `two = ![((0,…,0),0), ((0,…,0),1)]` (V, l.513): dois elos perpendiculares na origem; `incident_two_inter = {sharedFace}` por `decide` (l.532); **`card_FΛ_two = 11`, não 12** (l.536); `Hloc_add_Hloc_two` (l.552): `Hloc (two 0) + Hloc (two 1) = HΛ two + h sharedFace` — **a fórmula do termo de erro** da soma ingênua é exatamente `h χ sharedFace ∈ [0,2]`. O `FΛ` "bloqueia" o erro por construção: é `Finset.univ.biUnion (incident ∘ e)` (V, l.52) — conjunto de faces, sem multiplicidade.
- **Colidir duas faces no toro sem colidir os elos do bloco — CONSTRUÍDO (verificação numérica fora do Lean).** `L = 3`, `d = 1` (note: `2d+1 = 3 ≤ 3` **vale** — os elos não colidem e `per_updF_eq` continuaria valendo; só o limiar de bloco `2(d+1)+1 = 5 ≤ 3` falha). Bloco `e : Fin 2 → ZLink`, `e 0 = ((0,−1,0,0),(0:Dir))`, `e 1 = ((0,1,0,0),(1:Dir))` — injetivo, ambos na caixa `[−1,1]⁴`; imagens no toro `((0,2,0,0),0) ≠ ((0,1,0,0),1)` — **sem colisão de elos**. As faces `p = ((0,−2,0,0),(0,1)) ∈ incident (e 0)` e `p' = ((0,1,0,0),(0,1)) ∈ incident (e 1)` são distintas na rede e **colidem** em `P₀ = ((0,1,0,0),(0,1))` no toro (bases `(0,−2,0,0) ≡ (0,1,0,0) mod 3`). Modelo de sinais, `V ≡ 1`, `g = (−1,+1)`: `ΔS = 12` no toro, `ΔHΛ = 14` na rede — **a identidade `wilsonAction_updF_sub` falha por exatamente 2**, o valor de `h` na face contada duas vezes (com `g = (−1,−1)` os dois elos aparecem em posições invertidas de P₀ e cancelam — o contraexemplo exige o flip ímpar; variante μ₃ com `g = (ω,ω)`: 16,5 vs. 18, falha por 3/2). Conclusão: o limiar `2(d+1)+1 ≤ L` (V, l.181) é **exatamente** a barreira, e `incident_base_inBox` (V, l.123) é o lema que força o `d+1` (as bases das faces incidentes vivem em `[−(d+1),d+1]⁴`).
- **Qual caixa é controlada:** elos do bloco em `[−d,d]` (`he`), suporte de `f` em `[−d,d]` (`hs`), bases de faces em `[−(d+1),d+1]`; `inner_updF` (V, l.398) deriva `2d+1 ≤ L` por `omega` da hipótese mais forte para invocar `per_updF_eq` sobre `s` — hierarquia correta.
- **Lei conjunta vs. substituições condicionais sucessivas:** `KΛ e f = P e (bΛ·f) / ZΛ` (V, l.292) é a reposição **conjunta** pelo `piLaw μm ι` com o peso **conjunto** `bΛ = exp(−β·HΛ)` (faces compartilhadas contadas uma vez); o cabeçalho (V, l.33–34) declara explicitamente que nenhum varrimento de núcleos de um elo é usado nem alegado como reposição conjunta. `KΛ_one_eq` (V, l.297) compatibiliza com o caso de um elo.
- **Alternativa perigosa: bloco não injetivo.** Com `e i = e j`, `updF` repõe valor arbitrário na coordenada dobrada (Eixo 2); todos os enunciados C/D de bloco carregam `he_inj` (V, l.398/413/446/467).

## Eixo 6 — O núcleo de probabilidade

**Veredito: PASS NO ESCOPO.**

- **Construção densidade+imagem.** `dens` (VI, l.64): `bΛ(updF e U g)/ZΛ U` como `NNReal`; `ker` (VI, l.83): `(piLaw μm ι).withDensity dens` e depois `.map (updF e U ·)` — densidade primeiro, imagem depois. **Normalização:** `ker_univ` (l.120) via `integral_ker` com `f ≡ 1` e `KΛ_one`; `ker_isProbabilityMeasure` (l.125) é teorema porque `hR` é dado explícito (instância local por `haveI` nos usos). **Mensurabilidade em U:** `measurable_ker_apply` (l.136) via mensurabilidade conjunta (`measurable_dens`, l.73; `measurable_updF`, II l.82) e `lintegral_prod_right'`; `measurable_ker` (l.158) por `Measure.measurable_of_measurable_coe`.
- **Uso de Bochner:** `integral_ker` (l.96) é identidade de integrais de Bochner via `integral_map` + `integral_withDensity_eq_integral_smul`, **sem** alegação de integrabilidade — como documentado (l.20–21); nos usos com indicadores, a integrabilidade vem de medida finita (`ker_apply_eq`, l.129, com `haveI` da probabilidade).
- **Qual unicidade `bind_ker_eq` invoca:** `HasLocalLaw.unique` (LocalInfiniteMeasure l.74) ← `projectiveLimit_unique` da Pedra 65 — unicidade **entre soluções das leis locais**, não unicidade da medida de Gibbs para a especificação; o cabeçalho (VI, l.39–40) declara essa última **aberta**. `hasLocalLaw_bind_ker` (l.170) primeiro prova as leis locais do `μ.bind (ker e)` (o passo-chave reescreve `∫⁻ ofReal (KΛ 1_B) = μ B` usando `integral_eq_integral_KΛ`, l.178, e fecha com `hμ B s hB`), e só então a unicidade colapsa bind = μ.
- **Extensão dos testes locais à invariância global:** `measure_eq_lintegral_ker` (l.188) estende de eventos locais a **todo** B mensurável — via igualdade de medidas (`bind_ker_eq`), não via testes locais ampliados. Correto.
- **Refazer a prova para uma medida com apenas invariância (sem leis locais) — onde a inferência inversa falha.** Suponha apenas `μ.bind (ker e) = μ`. Ela dá, para cada B, **uma** equação escalar `μ B = ∫ KΛ 1_B dμ`, sem acesso aos valores `ofReal (P B)`. A cadeia do candidato não se aplica: o passo `rw [← integral_eq_integral_KΛ μm hR hμ he_inj …]` (VI, l.178) exige `hμ : HasLocalLaw`, e `HasLocalLaw.unique` (l.185) exige leis locais **dos dois lados**. Ademais, a invariância é preservada por misturas convexas, enquanto `HasLocalLaw` fixa valores — a inferência inversa (invariância ⇒ leis locais) é precisamente a unicidade de Gibbs, declarada aberta. Passo exato do bloqueio: VI l.178 e l.185.
- **Nome/tipo de biblioteca ≠ propriedade matemática:** `ker` é uma função mensurável com valores em `Measure`, probabilidade em cada ponto, composta por `Measure.bind` da Mathlib; a propriedade provada é igualdade de medidas e a identidade integral — nenhuma alegação sobre classes de tipos de "kernel" da biblioteca nem identificação com `condExp` (negada explicitamente, VI l.36–37).

## Eixo 7 — A σ-álgebra exterior e a identidade DLR

**Veredito: PASS NO ESCOPO.**

- **`extσ` e o preenchimento exterior.** `restOut` (VI, l.197) restringe aos elos fora de `range e` (subtipo); `extσ e = comap (restOut e)` (l.200); `extσ_le` (l.209) dá mensurabilidade produto de E — necessária para formar `μ (E ∩ B)`. `fillOut` (l.217) é seção mensurável com preenchimento pela identidade; `restOut_updF` (l.213) e `updF_fillOut_restOut` (l.229).
- **Qual σ-álgebra mede E vs. B:** E é `MeasurableSet[extσ e]` (comap), B é mensurável produto; a hipótese assimétrica é exatamente a do enunciado DLR (l.283–286).
- **Por que o valor do núcleo independe das coordenadas removidas:** `ker_fillOut` (l.238) — `ZΛ` não lê o bloco (`P_congr_off`), `dens` e a imagem dependem de `U` só via `restOut U` (`updF_fillOut_restOut`); daí `measurable_ext_ker` (l.248): `U ↦ ker e U B` é `extσ`-mensurável.
- **Igualdade global ⇒ forma localizada:** `measure_inter_eq_lintegral_ker` (l.283) = `measure_eq_lintegral_ker` aplicado a `E ∩ B` + `ker_inter_ext` (l.267: `ker e U (E ∩ B) = 1_E U · ker e U B`, via `mem_ext_iff`, l.259 — exterior é invariante pela reposição). Cadeia conferida linha a linha.
- **Condição exterior de probabilidade nula:** o cabeçalho (l.37) declara que **nenhuma** razão de massas é atribuída a um exterior individual de probabilidade zero — e nenhum teorema o faz (a identidade é integral, não pontual-em-U).
- **Evento exterior dependendo de infinitos elos:** permitido — `extσ` contém eventos sobre todo o complemento (p.ex. `⋂_{l ∉ range e} {U l = σ l}`, interseção enumerável, `extσ`-mensurável); a identidade só exige mensurabilidade. Não há restrição oculta a eventos locais.
- **Distinções exigidas:** fórmula integral (provada) vs. versão de esperança condicional (negada, l.36–37) vs. valor determinado por razão de massas (não atribuído) — três objetos separados corretamente.

## Eixo 8 — Composição e absorção

**Veredito: PASS NO ESCOPO.**

- **Absorção sem invariância global de medida:** `P_P_of_subset` (VI, l.321) é identidade **pontual** de operadores, via `integral_updF` aplicado a `(X := ι')` com a família `j : ι → ι'` — nenhuma medida invariante envolvida.
- **Orientação de j e ordens dos operadores:** `j : ι → ι'` com `e' (j i) = e i` (bloco pequeno dentro do grande), `j` injetiva por `e` injetiva (l.305); `updF_updF_of_subset` (l.302): repor o grande e depois o pequeno = repor o grande com o sorteio já sobreposto no subrange (`updF j g' g`) — os quatro casos (dentro de `range e`; em `range e' ∖ range e`; fora; valor no overlap) conferidos; a última reposição vence no overlap, como deve.
- **Hipóteses sobre f e U:** `f` mensurável e limitada (para `integral_updF`), `U` arbitrária — enunciado exato.
- **Quociente de pesos e faces comuns:** `ratio = exp (−β·(HΛ e' − HΛ e))` (l.356); `bΛ_eq_bΛ_mul_ratio` (l.360); `ratio_updF` (l.365): a diferença é soma sobre `FΛ e' ∖ FΛ e` (`FΛ_subset`, l.339) — **as faces comuns aos dois blocos cancelam exatamente** no `sdiff`, e as restantes não leem `range e` (`h_updF_of_not_mem_FΛ`, l.347, via `mem_incident_of` com `Adm` obtido de `incident_adm_mem`). Tratamento de face comum correto: nem contada duas vezes nem subtraída duas vezes.
- **Ataque com enumerações diferentes da mesma imagem:** se `e`, `e'` enumeram o mesmo range (j bijetiva), `KΛ_KΛ_of_subset` aplica nas duas direções sem contradição — e `FΛ`/`HΛ`/lei de `updF` só dependem do range. **Inclusão própria:** `e = one ℓ`, `e' = two` (j selecionando o índice): `KΛ two (K ℓ f) = KΛ two f` pontual — sem defeito.
- **Igualdade pontual vs. identidade de medida vs. trajetória:** o teorema (l.380–381) é igualdade **pontual** de funções, "for every bounded measurable f", sem hipótese de medida e **sem** qualquer alegação sobre aplicação repetida no tempo (varrimentos/dinâmica) — distinção mantida.

---

## Desafio opcional — DLR com E apenas globalmente mensurável: **contraexemplo construído**

**Pergunta da fita:** a identidade DLR com E exterior falha se a única exigência sobre E for mensurabilidade global, mesmo com a medida da 65? **Resposta: sim — exemplo concreto, com as duas massas computadas.**

- **Grupo/parâmetros:** `G = ℤˣ`, `μm = signLaw`, `χ = signChar`, `β = 1/40000` (extremo do regime; qualquer `0 < β ≤ 1/40000` serve), `μ = μsign = muInf signLaw (regime_sign …)` — a medida da Pedra 65 (instância `StandardBorelSpace ℤˣ` escopada, IV l.50; `μsign_hasLocalLaw`, IV l.521).
- **Bloco:** `e = one ℓ`, `ℓ = ((0,0,0,0), (0:Dir))` — injetivo.
- **E e B:** `E = B = Aev ℓ = {U | U ℓ = 1}` (IV, l.203).
- **E é globalmente mensurável:** preimagem de singleton por coordenada, `ℤˣ` discreto (`Aev_isLocalEvent`, IV l.205). **E não é `extσ (one ℓ)`-mensurável:** se `E = restOut ⁻¹' E'`, então `U₀ ≡ 1` e `U₀[ℓ ← −1]` têm o mesmo `restOut` mas diferem em E — contradição (contrapositiva de `mem_ext_iff`, VI l.259).
- **Massa esquerda:** `μ (E ∩ B) = μ (Aev ℓ) ≥ exp(−12β)/2 > 0` (`integral_ind_prescribed_ge` com `t = {ℓ}`, IV l.410).
- **Massa direita:** `∫⁻ U in E, ker e U B dμ = ∫ U, 1_{A} U · pK β (d ℓ U) dμ` — por `ker_apply_eq` (VI l.129) + `KΛ_one_eq` (V l.297) + `K_ind_eq_pK` (IV l.223), com `ofReal` de função não negativa.
- **Comparação:** `d ℓ U ≤ 12` (`abs_d_le`, IV l.148) e `pK β` estritamente crescente em d para β > 0 ⇒ `RHS ≤ pK β 12 · μ(A) < μ(A) = LHS`, pois `pK β 12 < 1` (`pK_lt_one`) e `μ(A) > 0`.
- **As contas das duas massas:** `LHS = μ(A)`; `RHS = ∫_A pK β (d ℓ) dμ`; a discrepância
  `LHS − RHS = ∫_A (1 − pK β (d ℓ U)) dμ ≥ (1 − pK β 12) · μ(A) ≥ [1/(1 + e^{12β})] · [e^{−12β}/2]`.
  Em `β = 1/40000` (`12β = 3·10⁻⁴`): `≥ 0,49992… × 0,49992… ≈ 0,2499` — **a identidade falha por pelo menos ≈ 1/4 da massa total**. (Contribuição mínima alternativa via B₊: `(1−pK β 12)·pK β 12·(e^{−12β}/2)^{|(nbr ℓ)|} ≈ 9,5·10⁻⁷` — também > 0.)
- **Leitura:** a exigência `E ∈ extσ e` não é conforto formal — é o que permite `ker_inter_ext`. Com E apenas globalmente mensurável, `ker e U (E ∩ B) ≠ 1_E U · ker e U B` (a reposição reescreve a coordenada de que E depende), e a identidade DLR colapsa já para um bloco de **um** elo, na própria medida da 65. Isto **confirma** a hipótese do teorema; não é defeito do candidato. Registro da fita: não é requisito de aprovação nem convite a ampliar a árvore — e não ampliei.

---

## Matriz de tentativas efetivas

| Eixo | Alternativa perigosa tentada | Onde esbarra (nome/linha) | Menor contraexemplo / passo que impede |
|---|---|---|---|
| 1 | Trocar a ordem da palavra | `word_per` (I l.295) vs. `Basic.plaquette` (Basic l.40) | identidade com a ação quebraria; ordem confere termo a termo |
| 1 | L = 1 | `toTorus_injOn` (I l.341) / `shift_ne_self` (I l.320) | faces `(x,(a,j))` e `(x−e_j,(a,j))` colidem; imagem 6→3 (verificado) |
| 1 | Igualdade de ações (não de diferenças) | `wilsonAction_update_sub` (I l.446) | falsa já no flip de um elo no modelo de sinais; forma de diferenças é a provada |
| 1 | Faces não admissíveis (μ≥ν) | `toTorus_adm` (I l.304) / `admissiblePlaquettes` | sairiam dos somandos da ação; excluídas |
| 2 | Suprimir injetividade | `updF_preimage_pi` (II l.120) | `X=Unit, ι=Fin 2, e` constante, `s={1}`: massas 1/2 vs 1/4 |
| 2 | L = 2d na caixa | `modFin_injOn` (II l.315) | `−d ≡ d (mod 2d)` com `−d ≠ d` na borda |
| 2 | Lei de referência assimétrica ν≠μm | `measurePreserving_updF` (II l.147) | imagem = produto com ν no range ≠ original; não alegado |
| 3 | Dividir por Z sem cota inferior | `Z_pos` ← `exp_neg_le_bW` (III l.173/124) | precisa `|χ|≤1` **e** `β≥0`; regime é a hipótese exata |
| 3 | Exigir `star ℓ` na caixa | `inner_update` (III l.305) | desnecessário: `aW_gibbsWeight_update` não usa caixa; caixa só em `s` e `ℓ` |
| 4 | Detectar face omitida em β=0 | `pK_injective` (IV l.189) | impossível: `pK 0 ≡ 1/2`; `beta_zero_blind` (l.491) |
| 4 | Condicionar num vizinho só | `measure_A_inter_Bev` (IV l.320, hipótese `hd`) | `d` não é constante fora dos cilindros inteiros |
| 4 | Esquecer a massa do condicionante | `detect_in_measure` (IV l.481) | sem `measure_Bev_pos` o cancelamento é vazio; cota `(e^{−12β}/2)^{|t|}` |
| 5 | Somar energias por elo | `Hloc_add_Hloc_two` (V l.552) | erro = `h sharedFace`; `FΛ` conta a face uma vez (`card_FΛ_two = 11`) |
| 5 | L = 2d+1 para blocos | `toTorus_injOn_FΛ` (V l.135) | **construído**: L=3, d=1, bloco `{((0,−1,0,0),0),((0,1,0,0),1)}`: faces colidem sem elos colidirem; ΔS=12 ≠ 14=ΔHΛ |
| 5 | Varrimento de um elo = bloco | cabeçalho V l.33; `KΛ` (V l.292) | reposição conjunta com `HΛ` sem duplicidade; varrimento não alegado |
| 6 | Invariância ⇒ leis locais | VI l.178 (`integral_eq_integral_KΛ`) e l.185 (`HasLocalLaw.unique`) | misturas preservam invariância; valores não fixados; é a unicidade de Gibbs aberta |
| 6 | `ker` = `condExp` da Mathlib | cabeçalho VI l.36–37 | não alegado; só a forma integral |
| 7 | E apenas globalmente mensurável | `ker_inter_ext` (VI l.267) / `mem_ext_iff` (l.259) | **desafio opcional**: falha por ≥ ~1/4 de massa na medida da 65 |
| 7 | Razão de massas para exterior nulo | cabeçalho VI l.37 | não atribuída; identidade é integral |
| 8 | Absorção exigindo invariância global | `P_P_of_subset` (VI l.321) | identidade pontual pura de reamostragem |
| 8 | Composição como trajetória temporal | enunciado VI l.380–381 | só igualdade pontual; nenhuma dinâmica alegada |

## Separação exigida pela fita

- **Questões de mérito:** nenhuma encontrada. As cadeias C→D (III, V), a geometria de incidência (I), a reamostragem (II), o modelo de sinais (IV), o núcleo e DLR (VI) e a absorção (VI) sobreviveram a todos os ataques; os dois contraexemplos construídos (Eixo 5, L=3/d=1; desafio opcional, E exterior) atacam **hipóteses removidas**, não os teoremas enunciados — e confirmam que os limiares/hipóteses são os exatos.
- **Hipóteses expressas:** `Regime β χ` (0 ≤ β ≤ 1/40000, χ mensurável, |χ| ≤ 1); injetividade de `e` em todos os pontos de valor; `2 ≤ L` (um elo), `2d+1 ≤ L` (janela), `2(d+1)+1 ≤ L` (bloco); caixas `[−d,d]` para bloco e suporte; `StandardBorelSpace G` ou `Code G` apenas nas especializações de existência.
- **Omissões de escopo:** nenhuma não declarada. O cabeçalho de VI declara aberta a unicidade de Gibbs para a especificação; os cabeçalhos negam varrimentos, gauge, gap espectral, limite contínuo, β > 1/40000, outros grupos, influências individuais.
- **Imprecisões de redação:** (i) `|star ℓ| = 19` (I, l.109) e `|nbr ℓ| = 18` (IV, l.11/19) corretos mas não formalizados, sem uso; (ii) nenhuma outra. Correção mínima: **nenhuma necessária**; opcionalmente formalizar `card_star`/`card_nbr` ou remover os números dos cabeçalhos.

## Veredito global

**PASS NO ESCOPO** para C = `74a4ed7325f6dee9fdf504b55064fd99360def15` — os oito eixos PASS NO ESCOPO; desafio opcional respondido por construção (a identidade DLR falha com E apenas globalmente mensurável, na medida da 65, por ≥ ~1/4 de massa), confirmando que a hipótese `extσ` é a exata. Não aleguei execução Lean nem inspeção de saídas de axiomas; não editei, não integrei, não criei commit/tag/PR/CI/Release/depósito, não compartilhei com outro revisor, não iniciei a Pedra 67.

**HARD STOP em C.**
