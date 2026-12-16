# RELATORIO 64-K-ADV — Revisão adversarial da Pedra 64

**Candidato C:** `5c3ac0a7b9845ae575121fe7ce633053c8462c09` ("Stone 64: local observables of Z^4, comparison of two volumes, the limit functional, and local events (five modules)")
**Base S:** `509d79a3b75317bcdf9a197994815d8401d08571` (PR 55, Version 63) — fixada pelo objeto de commit, não por tag.
**Fita:** `00_FITA_64-K-ADV.md` (pacote `PEDRA64_PARA_KIMI.zip`, SHA-256 `3c8f5c5c62f4cc27a8b282ef7e3d1db6da0b68259fa7a4c10f77761ec9ae71db`). Seis perguntas de ataque; primeira passagem independente.
**Data da revisão:** 2026-12-17. Carimbos em **UTC+8** (horário do sandbox).
**Modalidade:** leitura adversarial integral; **sem execução Lean nesta revisão** (sem toolchain no sandbox). Os `#print axioms` do fonte foram tratados como comandos, não como saídas observadas; as alegações de build da mensagem de commit (135 módulos, 853 certificados, subconjunto de {propext, Classical.choice, Quot.sound}) não são reproduzíveis aqui e ficam como declaração do construtor. Nenhuma alteração ao candidato, nenhuma integração, nenhuma publicação.

---

## 1. Custódia (todas as verificações passaram)

1. **Manifesto:** 33/33 itens OK (conteúdo e cobertura).
2. **Reconstrução Git** (rota manual, equivalente ao utilitário `reconstruir.py`, cujo código li antes — mesmos passos, sob meu controle): `index-pack` de `BASE/base63.pack` (pack `bbaeb282…`), marcador shallow em S, `refs/auditoria/base63` = S; `bundle verify` OK (requer S, head único `refs/heads/stone64` = C); `unbundle` OK; `checkout --detach C`; **pai único de C = S** (`%H %P %T` conferido); árvores: raiz C `2f52117563b3…`, Phase3 C `f20112d957…`, LatticeGauge C `eb9e5128af…`, raiz S `0923e85a1a…`, Phase3 S `f39cd2bfe4…`, LatticeGauge S `0029b3a163…` — todas conferindo com CUSTODIA.md.
3. **Recomputação independente dos objetos tree** (basenames, modos 040000→40000): as seis árvores acima recomputadas em Python batem com `git rev-parse` no nível correspondente — 0 divergências.
4. **Diff:** reconstruído com `core.abbrev=7`, byte-idêntico a `GIT/stone64_candidate.diff`; `--numstat`: cinco módulos novos (+438, +503, +204, +276, +375) e `lakefile.toml` ±1 (hunk de uma linha acrescentando exatamente os cinco nomes, na ordem de dependência). `fsck --full` limpo. Nenhum remote configurado.
5. **Identidade das cópias:** FONTES == LEITURA/candidato == checkout para os cinco módulos e o lakefile (`cmp`, byte a byte); LEITURA/base63 == checkout para os 15 arquivos de interface. Blobs dos cinco módulos batem com a tabela de CUSTODIA (03b7f423…, 2107ab59…, ad7a2de8…, d9c817d0…, 64a65ae0…).
6. **Continuidade da cadeia:** a Phase3 de S é **a mesma árvore** do candidato da Pedra 63 que auditei (`f39cd2bfe4…`), e os cinco módulos 63 têm em S os mesmos blobs já aprovados (e5a6e1d6…, dc640880…, 46542bb3…, 030657ff…, 16f7083f…) — a base desta pedra é byte-idêntica à que já passou.
7. **Commit:** autor Claude <noreply@anthropic.com>, epoch 1797442963; assinatura SSH **presente, não autenticada** (nível L3 — sem allowedSignersFile; não confundo presença com autenticação). `lake-manifest.json` inalterado (`c376bbe93b…`, mesmo pin desde a Pedra 58; toolchain v4.15.0).

## 2. Material efetivamente lido

**Integral, linha a linha, na ordem de dependência:** LocalObservableDomain.lean (204/204), LocalWindowComparison.lean (375/375), LocalExpectationLimit.lean (503/503), LocalSquareCorrelation.lean (276/276), LocalEventProbability.lean (438/438).

**Interfaces de S verificadas nos pontos de uso** (checkout completo, não só os extratos): `gibbsExpectation`/`realZ`/`gibbsWeight`+`gibbsWeight_pos`+`gibbsWeight_le_one` (Gibbs); `measurable_gibbsWeight`, `integrable_gibbsWeight` (Expectation l.80–88, hipóteses `mχ, 0≤β, χ≤1` — casando com o uso via `chi_le_one`), `gibbsExpectation_const` (Expectation l.108–118, via `realZ_pos`+`div_self`), `abs_gibbsExpectation_le` (l.120ss); `gibbsExpectation_nonneg` (LogPartitionResponse l.45–58 — a razão do import em I); `exists_wilsonAction_bound` (WilsonExpectation l.23); `gibbsExpectation_translate`, `translate`, `transAll`/`shiftAll`+`shift_iterate_coord*` (Translation / Stone 63-IV); `gibbsExpectation_transAll` (63-IV); toda a máquina 63-I/II/III/V (`activityRestrictedExpectation_transport`, `good_boxW`, `boxW_image`, `r_boxW_eq_ext`, `depth*`, `ext`, `abs_gibbsExpectation_sub_activityRestrictedExpectation_le_local_exp_decay` v61, `E`, `E_le`); da 63-IV/V: `F`, `τ`, `c`, `cseq`, `cinf`, `cinf_unique`, `abs_cinf_le`; da 62: `ShiftedSquareSeparation.dir0/dir1/dir2`, `wilsonLoop_sqLoop_translate_iterate` (via `F_translate_iterate_dir`), e da testemunha: `signLaw`, `signChar`, `gibbsExpectation_sqLoop_zero`, `gibbsExpectation_sqLoop_sq`.

**Higiene:** os cinco módulos não contêm `sorry`/`native_decide`/`set_option`/`axiom`/`admit` (única ocorrência: a própria declaração de higiene dos cabeçalhos). Imports: exatamente a cadeia esperada.

## 3. Veredito global e tabela por eixo

**PASS NO ESCOPO** para C. Nenhum defeito encontrado nos seis eixos; quatro observações sem impacto (§10). Duas questões da fita pediam "contraexemplo ou estimativa melhor": produzi as duas análises no papel — uma **falsidade** (a dependência geométrica do limiar é irremovível, eixo 3) e uma **delimitação de alcance** (a aditividade enumerável fora do suporte comum é não-provada, não falsa, eixo 6) — ambas a favor do desenho do candidato.

| Eixo | Objeto | Veredito |
|---|---|---|
| 1 — o observado é o pretendido? | LocalObservableDomain | PASS |
| 2 — comparação entre volumes | LocalWindowComparison | PASS |
| 3 — ordem dos limites | LocalExpectationLimit (D) | PASS (+ contraexemplo meu à versão sem `d`) |
| 4 — domínio de ω | LocalExpectationLimit (E) | PASS |
| 5 — ligação 62–63 | LocalSquareCorrelation | PASS |
| 6 — aditividade | LocalEventProbability | PASS |

---

## 4. Eixo 1 — o objeto observado é o pretendido? (LocalObservableDomain)

**Tese atacada:** um observável local de ℤ⁴ é lido no toro por projeção, **sem** injetividade global (`per L U = U ∘ qLink L`, `pull L f = f ∘ per L`, módulo I l.135–138).

**Ataques e pontos decisivos:**

1. **Coordenadas negativas.** `modFin L z = ⟨(z % L).toNat, …⟩` com `%` = `Int.emod`, o resto **não-negativo** (l.94–99: `Int.emod_nonneg` + `Int.emod_lt_of_pos` dão 0 ≤ z%L < L). Teste: z = −1, L = 3 ↦ 2 ✓ (não o resto truncado −1, que seria lixo). `modFin_add_nat` (l.108–116): `modFin (z+a) = modFin z + a` via `Int.add_emod` — a aritmética de Fin casa com a de ℤ mod L ✓.
2. **Colapso em L = 1.** `modFin 1 z = 0` para todo z; `qSite 1` colapsa tudo na origem; `pull 1 f` lê todos os elos no mesmo elo. Nenhuma injetividade é necessária porque nenhuma é usada: o cabeçalho declara (l.29–31) "the periodization is a projection (…) no injectivity is claimed or needed", e os teoremas downstream nunca invertem `qLink` — só transportam **valores lidos**. O colapso em L = 1 é inofensivo para a cadeia (e aparece de forma controlada no teste de sinais, eixo 5).
3. **Orientações de ligação.** `ZLink = ZSite × Dir` — só direções positivas, a mesma convenção do toro (`Link L = Site L × Dir`); `qLink` preserva a direção (l.132). Passos para trás existem só dentro de caminhos de Wilson (via inversos), não como elos — consistente com toda a biblioteca.
4. **Caixa assimétrica.** `InBoxZ d` é a caixa simétrica [−d,d]⁴; um suporte assimétrico é coberto por `exists_box` (l.70–86, indução no Finset com `max`) com d eventualmente maior que o necessário — nenhuma minimalidade é reivindicada ou usada. A comparação (eixo 2) aceita qualquer apresentação (s, C, d) e produz a cota correspondente; duas apresentações do mesmo observável dão duas cotas válidas (o mínimo vale, sem contradição).
5. **Sentido da translação.** `qSite_add_e` (l.158–159): `q(z + e_i) = shift (q z) i` — o passo unitário positivo de ℤ⁴ vai para o `shift` positivo do toro. Conferido contra `shift` (Basic) e contra o sentido de `translate` (Translation l.44–45: `(translate d U)(x,μ) = U(shift x d, μ)` — ler a configuração transladada = ler na posição deslocada). O encadeamento `per_translate` (módulo III l.372–375) usa exatamente essa compatibilidade.

**Veredito do eixo: PASS.** O objeto é o pretendido; a não-injetividade é assumida como desenho e nunca explorada como se fosse injetividade.

## 5. Eixo 2 — a comparação entre volumes é legítima? (LocalWindowComparison)

**Tese atacada:** `abs_A_sub_A_le` (II l.316–337): para `2(R+d)+2 ≤ M ≤ N`, no regime `0 ≤ β ≤ 1/40000`, χ mensurável, |χ| ≤ 1: `|A_M f − A_N f| ≤ K64 C |s| · E(R)`, `K64 C n = 4·C·e^{8n/113}`, `E R = e^{−(R+1)/2}`.

**A cadeia, verificada peça a peça:**

1. **Recentrar por a = R+d** (`vec`, `jSite`, `jLink`, II l.53–57): o suporte em [−d,d]⁴ cai em [R, R+2d]⁴. `coord_val` (l.103–109): para |z| ≤ d, `w = z + (R+d)` satisfaz `0 ≤ R ≤ w ≤ R+2d` e `w < L` (de `2(R+d)+2 ≤ L`) — logo `modFin` lê `w` **sem dobra** (`modFin_val_of_lt`). A hipótese `2(R+d)+2 ≤ L` é exatamente a que mantém a janela longe da costura (papel de `B+2 ≤ L` da Pedra 63-II, com `B = 2(R+d)`).
2. **Profundidade sem erro de unidade.** `depth_jSite` (l.123–133): coordenadas em [R, R+2d] dão `depth = min(t+1, B+1−t)` com `t = R`: `min(R+1, R+2d+1) = R+1`; `t = R+2d`: `min(R+2d+1, R+1) = R+1` — **exatamente R+1 nas duas bordas**, nenhuma unidade perdida. `sL_separated` (l.207–219) fecha com `depth_le_of_walk` (63-II) e `depth_eq_zero_of_not_inBox`: `WalkBarrierSeparated (sL) (ext (2(R+d))) (R+1)`, na convenção `n ≤ length+1` já auditada. **Atalho pela costura:** idem Pedra 63 — cruzar a costura já é estar no exterior (profundidade 0) e o potencial cobre o passo de volta; nenhum atalho encurta.
3. **Cast exato entre os dois toros.** `castLE_modFin` (l.142–147) + `castLink_jLink` (l.150–165): no suporte recentrado (coordenadas em [R, R+2d], sem dobra nos dois lados), `castLink h (j_M l) = j_N l` — a identificação M↔N do suporte é **igualdade de elos**, não só de valores. `image_sL` (l.232–238) transporta o suporte inteiro; `card_supportLinkFinset_sL_le` (l.202–204): `card(jLink '' s) ≤ |s|` (a imagem pode colapsar — a cota usa `|s|` do lado ℤ⁴, direção segura: prefator **maior**).
4. **As hipóteses de `restricted_g_eq` (l.254–262), uma a uma:** `h : M ≤ N`; `DependsOnlyOnZ f s`; suporte na caixa d; `2(R+d)+2 ≤ M`; **β, χ arbitrários** — sem mensurabilidade, sem regime (o transporte é a igualdade formal da 63-I, disciplina que a errata 63-C1 pediu e que aqui vem nativa). Confronto com a estimativa analítica `abs_A_sub_restricted_le` (l.293–313): esta **sim** carrega o regime (hβ, mχ, hχabs, hsmall) + `IsLocal f s C`, e aplica o lema v61 com `DependsOnlyOn g sL` (l.177–183), `measurable_g` (l.191–192), `0 ≤ C`, `|g| ≤ C` (l.194–195) e a separação de (2). O termo médio morre pela igualdade exata (3); o triângulo fecha com `K64` (l.330–337, `ring` confere `2+2=4`).
5. **Extremos.** `R = 0`: separação n = 1 vacuamente verdadeira (convenção `1 ≤ length+1`), cotas triviais — mesmo comportamento honesto da 63 (conteúdo da cota contra o trivial 2C começa mais adiante; cf. errata 63-C1). `d = 0`: suporte pontual, tudo vale. `L = 1`: excluído das comparações por `2(R+d)+2 ≤ M`.
6. **`gibbs_g` (l.266–269):** a média plena do recentrado é `A_L f` por `gibbsExpectation_transAll` (63-IV; invariância por translação da expectativa **plena**, sem hipóteses extras — verificado na interface). Sentido conferido: `g_L U = f(l ↦ U(jLink l))` (l.87–93) lê o entorno da origem de ℤ⁴ na região do toro em torno de `(a,a,a,a)` — e a invariância paga a volta à posição original.

**Veredito do eixo: PASS.** A correspondência de janelas é a da 63 com a caixa recentrada; o transporte cobre **todos** os elos do suporte (imagem exata), e a razão de somas (gás restrito numerador/denominador) é a mesma já aprovada.

## 6. Eixo 3 — os limites têm a ordem correta? (LocalExpectationLimit, parte D)

**Reconstrução ε–Cauchy** (`cauchySeq_Aseq`, III l.153–162): fixados o modelo e o observável **com sua apresentação** (f, s, C, d) — dados `ε > 0`, escolhe-se `R` com `K64 C |s| · E R < ε` (`exists_R_of_pos64`, l.121–131: `E R ≤ 2/(R+3)` da 63-V + arquimedeanidade; funciona também para C = 0), depois o limiar `N₀ = 2(R+d)+2` sobre os **índices**; para `m, n ≥ N₀`, os lados `m+1, n+1` cumprem as hipóteses de `abs_A_sub_A_le'` (a versão **simétrica**, l.143–150, com `le_total` + `abs_sub_comm` — necessária porque os dois índices não vêm ordenados) e `|A_{m+1} f − A_{n+1} f| ≤ K64 C |s| E R < ε`. Módulo explícito; sem "limitada converge", sem monotonicidade, sem medida infinita — a mesma disciplina da 63-V. **Ordem de quantificadores legítima:** o observável é parâmetro fixo antes de ε; a dependência de N₀ em (C, |s|, d) é permitida.

**Passagem ao erro de volume finito** (`abs_A_sub_ω_le`, l.184–195): M fixo, `le_of_tendsto` com a cota eventual (n ≥ 2(R+d)+2) independente de n — mesmo padrão da 63-V, verificado.

**Quem se fixa antes de M₀** (`exists_M0`, l.198–207): o modelo (μm, β, χ no regime), **d, n, C₀, ε** — nunca o observável. Para todo f com `IsLocal f s C`, `|s| ≤ n`, `C ≤ C₀`, suporte na caixa d: `|A_M f − ω f| ≤ K64 C |s| E R ≤ K64 C₀ n E R < ε` via monotonicidade `K64_le` (l.134–137). ✓

**Tentativa de remover a dependência geométrica (pedido explícito da fita) — a afirmação mais forte é FALSA, não apenas não-provada.** Contraexemplo no papel (modelo de sinais, que está no regime: β = 0, signChar mensurável, |signChar| ≤ 1): seja `f_D(U) = ρ(U(ℓ₀))·ρ(U(ℓ_D))` com `ℓ₀ = (0,dir0)`, `ℓ_D = ((D,0,0,0),dir0)`, ρ a leitura ±1. Então `f_D` é local com `|s| = 2`, `C = 1` para todo D, e a β = 0 (medida produto, elos independentes): `A_L f_D = 1` se `L | D` (os dois elos colidem no toro e `ρ² = 1`), `= 0` se `L ∤ D` (independência, `E[ρ] = 0`). Logo `ω(f_D) = 0` (a cauda L > D não tem divisores de D). Mas em `M₀ = D`: `A_{M₀} f_{M₀} = 1`, erro = 1 > ε para ε < 1. Como D é arbitrário com `(n, C₀) = (2, 1)` fixos, **nenhum M₀ independente de d serve**: a dependência geométrica do limiar é irremovível. (Coerente com a obstrução de periodicidade das Pedras 62–63: é o mesmo fenômeno de retorno em `L | D`.) Distinção pedida pela fita: isto é **falsidade da afirmação fortalecida**, não falha da prova — o teorema enunciado (com d) permanece correto e seu limiar é da forma necessária.

**Estimativa melhor?** Sem remover d: a cota `K64 C₀ n E R` é a da rota (2 volumes × 2·C·e^{8n/113}); não encontrei folga explorável que não fosse a já catalogada na 62 (parâmetro de separação ótimo) — fora do escopo aqui.

**Veredito do eixo: PASS.**

---

## 7. Eixo 4 — O domínio de ω (PASS)

A fita pede: testar `limUnder` fora das hipóteses de convergência; adição, escalares dos dois sinais, constantes, ordem, positividade dos quadrados, invariância, possível multiplicatividade; separar identidades formais das que precisam de integrabilidade/regime analítico; não conceder estrutura de estado/medida empacotada.

### 7.1 `ω` é total — e a disciplina de hipóteses é a correta

`ω μm β χ f := limUnder atTop (Aseq μm β χ f)` (l. 164–167 de `LocalExpectationLimit.lean`). `limUnder` é uma função **total**: fora de convergência devolve um valor de descarte (o `Classical.choose` de um existencial falso, na convenção de Mathlib). Ataque executado: procurei todo uso do **valor** de ω fora de hipóteses que impliquem convergência. Resultado — a partição dos teoremas é exatamente a que a lógica exige:

| Teorema | Hipóteses | Natureza |
|---|---|---|
| `tendsto_Aseq` (l. 170) | regime (hβ, mχ, hχabs, hsmall) + IsLocal + caixa | convergência |
| `ω_unique`, `abs_A_sub_ω_le` (l. 177, 184) | regime + localidade | valor |
| `ω_add` (l. 277), `ω_smul` (l. 289), `ω_nonneg` (l. 314), `abs_ω_le` (l. 323), `ω_mono` (l. 330) | regime + localidade | valor |
| `ω_const` (l. 301), `ω_one` (l. 310) | hβ, mχ, hχabs — **sem hsmall** | valor (convergência exata, sem comparação) |
| `ω_congr` (l. 343), `ω_Tf` (l. 428), `ω_fZ_translate` (l. 201 de `LocalSquareCorrelation.lean`) | **nenhuma** | identidade de sequências |

Os três últimos são incondicionais **porque operam termo a termo**: `ω_congr` é `funext` (as funções são iguais, não apenas iguais q.t.p.); `ω_Tf` decorre de `A_Tf` (l. 423) — igualdade `A_L(Tf v f) = A_L f` válida em **todo** volume L, via `per_translate` + `gibbsExpectation_translate` + `vec_decomp` — logo as **sequências** `Aseq` são iguais e seus `limUnder` coincidam, convergindo ou não. `ω_fZ_translate` é `fZ_add` + `ω_Tf`. Esta é exatamente a fronteira correta: são incondicionais os teoremas demonstráveis por igualdade de sequências; todo teorema sobre o valor carrega o regime que dá convergência via `tendsto_Aseq`. **Nenhum uso do valor de descarte foi encontrado.**

### 7.2 Adição e escalares dos dois sinais

Tentei distribuir `limUnder` sobre a soma sem convergência: em geral `limUnder (a+b) ≠ limUnder a + limUnder b` quando os ramos não convergem (valores de descarte não somam). O candidato não comete isso: `A_add` (l. 232) exige o regime — a integrabilidade de `pull (f+g) · peso` precisa de mensurabilidade (rota `integrable_pull_mul_weight`, verificada nas interfaces) — e `ω_add` exige regime + localidade dos dois fatores, porque cada ramo precisa convergir por `tendsto_Aseq`. Correto.

Escalares: `A_smul` (l. 248) é **incondicional** (nem hβ) — e deve ser: `integral_mul_left` vale termo a termo na integral de Bochner totalizada, sem integrabilidade. Já `ω_smul` (l. 289) exige regime — e deve: `limUnder (a·seq) = a·limUnder seq` é `Tendsto.const_mul`, que precisa da convergência da sequência. Verifiquei os dois sinais: `ω_mono` (l. 330) usa `hf.smul (-1)` — o escalar −1 entra pela estabilidade algébrica de `IsLocal` (constante `C·|-1| = C`), e a rota `g + (−1)·f ≥ 0` está correta. Sem assimetria de sinal.

### 7.3 Constantes, ordem, quadrados, multiplicatividade

**Constantes.** `ω_const` e `ω_one` convergem **exatamente** (`A_L(const c) = c` em todo volume, via `gibbsExpectation_const` + normalização de probabilidade), por isso dispensam hsmall: nenhuma comparação entre volumes é invocada. O candidato enuncia exatamente assim — regime sem hsmall. Verificado que `A_const`/`A_nonneg`/`abs_A_le` seguem pela rota `realZ_pos` (normalização estritamente positiva do denominador de Gibbs). Nada concedido além disso.

**Ordem.** `ω_mono` reconstruída: `ω g − ω f = ω(g + (−1)f) ≥ 0` por `ω_nonneg` aplicado à diferença local no suporte-união (`inBoxZ_union`). As hipóteses `IsLocal` de f e g com caixas possivelmente distintas `d, d'` são tratadas separadamente — sem confusão de raios.

**Positividade dos quadrados.** Não há teorema nomeado `ω(f²) ≥ 0`. Ataque: tentei derivá-lo — `IsLocal.mul hf hf` dá localidade de `f·f`, `0 ≤ f U * f U` pontualmente, e `ω_nonneg` conclui `0 ≤ ω(f²)` sob regime. Derivação fecha em três passos com o material do módulo. Ausência do teorema nomeado é cosmética (Observação O2), não lacuna lógica.

**Multiplicatividade — não reivindicada, e corretamente.** `grep` nos cinco módulos: nenhum `ω_mul`. E não poderia haver: ω **não** é multiplicativo em geral — é exatamente o que a correlação truncada mede. O próprio teste de sinais do candidato refutaria qualquer multiplicatividade: `ω_sign_sq : ω(f₀·f₀) = 1` enquanto `ω_sign_zero : ω(f₀) = 0`, logo `ω(f₀²) = 1 ≠ 0 = ω(f₀)²`. O candidato reivindica linearidade + positividade + normalização + invariância por translação — o conteúdo de um **estado** sobre os observáveis locais — sem empacotar `Measure` ou estrutura de álgebra de estados (o cabeçalho de `LocalEventProbability.lean`, l. 31, declara expressamente: "No `MeasureTheory.Measure` on `Ω G` is constructed"). Não concedo estrutura além da demonstrada — e nenhuma é pedida.

**Invariância.** `ω_Tf` incondicional para todo `v ∈ ℤ⁴`, incluindo componentes negativas — `A_Tf_zsmul` (l. 409) cobre `n : ℤ` nos dois sentidos, e `vec_decomp` decompõe um vetor geral. Testei o ataque "translação só vale para v ≥ 0": refutado pela presença do caso `zsmul` negativo.

**Veredito do eixo: PASS.**

---

## 8. Eixo 5 — A ligação exata às Pedras 62–63 (PASS)

A fita pede: ordem dos elos do quadrado, inversas, posição do deslocamento, produto, centramento; k fixo vs k = 0 vs k = L; modelo de sinais; constante herdada; tentar deduzir consequência falsa da periodicidade ou de fatoração.

### 8.1 Ordem, inversas e deslocamento

`fZ χ x U = χ(U(x,d0) · U(x+e d0,d1) · (U(x+e d1,d0))⁻¹ · (U(x,d1))⁻¹)` (l. 56 de `LocalSquareCorrelation.lean`): ordem `+0, +1, −0, −1` com inversas nas posições 3–4 — a mesma de `holonomy_facePath`/`sqLoop` que auditei link a link na Pedra 62 (ali verificado por defeq contra o `facePath`, Pedra 63, §do eixo de herança). A ponte formal é `pull_fZ` (l. 125): `pull L (fZ χ x) = SquareWindowComparison.sqLoop χ (qSite L x)` — identidade com o **mesmo** `sqLoop` auditado, não uma cópia local. Se a ordem ou as inversas divergissem, a reescrita não fecharia; em leitura, os dois lados expandem para o mesmo produto de quatro fatores (conferido termo a termo no papel).

Deslocamento: `pull_fZ_shift` (l. 151) posiciona o segundo quadrado em `(k : ℤ) • e dir2` — a direção 2, exatamente o `τ` = translate dir2 da correlação `c(k)` auditada na Pedra 63. O centramento: `A_fZ_corr` usa `h0 : pull L (fZ χ 0) = F χ (origin L)` — o mesmo `F`/`origin` do módulo de janelas. Produto: `pull_mul` distribui o pullback sobre o produto antes da reescrita. Sem deslocamento de índice, sem direção trocada.

### 8.2 `A_fZ_corr`: toda a força está em não ter hipóteses

`A_fZ_corr` (l. 166–171): `A_L(f₀ f_{k e₂}) − A_L(f₀)·A_L(f_{k e₂}) = c_L(k)` para **todo** k, sem hβ, sem mχ, sem hsmall — é puro desdobramento (`unfold A c truncatedCorrelation; rw [pull_mul, h0, pull_fZ_shift]`). Isso está correto: é uma identidade algébrica de definições em volume finito. Em particular k = 0 dá a variância truncada na mesma face — coerente com a condição de anulação de `hasLatticeMassGap_iff` da errata 63-C1 (o candidato não afirma que ela se anula; apenas a identifica). E k = L dá um número finito-volume legítimo (o retorno do quadrado a si mesmo pelo toro) — nenhuma consequência é extraída dele.

`ω_fZ_corr` (l. 174–188) restringe a k ≥ 1 com regime completo e conclui `= cinf μm hβ mχ hχabs hsmall hk` via `cinf_unique`: reconstruí a prova — os três `tendsto_Aseq` (para f₀, f_{k e₂} e o produto, com suportes `sqZ` e união) alimentam `(h3.sub (h1.mul h2)).congr`, e a congruência termo a termo é `A_fZ_corr` em `n + 1`. A restrição k ≥ 1 é **herdada** do domínio de `cinf` (auditado na 63: o limite só foi construído para k ≥ 1) — não é um furo novo. k = L nunca é passado ao limite: o limite fixa k antes de L = n+1 correr — a obstrução de periodicidade permanece respeitada.

Constante herdada: `abs_ω_fZ_corr_le` (l. 191) reescreve por `ω_fZ_corr` e aplica `abs_cinf_le`, herdando **exatamente** `3·e^{48/113}·e^{−(k−1)/2}` — a cota v62 auditada, sem inflação silenciosa (nenhum fator extra de `K64`; a cota do limite é a cota de `cinf`, e o passo a passo não introduz termo adicional — verificado que o `rw` não deixa resíduo).

### 8.3 O modelo de sinais e a sutileza L = 1

`A_sign_zero` (l. 212) exige `2 ≤ L` — corretamente: em L = 1 os quatro elos do quadrado colapsam e `fZ` lê `χ(1) = 1`, não 0 (o mesmo colapso do eixo 1). O candidato **não** afirma `A_1 = 0`. E `ω_sign_zero` (l. 224) trata disso com `eventually_atTop.2 ⟨1, …⟩`: a sequência `Aseq` só é constantemente 0 a partir de n ≥ 1 (L = n+1 ≥ 2), o que basta para `limUnder`. Já `A_sign_sq` vale em todo volume (ρ² = 1 inclusive no colapso), por isso `ω_sign_sq` (l. 232) não precisa de `eventually`. Assimetria legítima e bem colocada. `ω_sign_var = 1` (l. 240) por substituição — consistente com a leitura da 63-C1 (variância 1 mata `HasLatticeMassGap` naquela instância; aqui é só o cálculo).

### 8.4 Tentativa de deduzir consequência falsa

Três tentativas: (i) "por periodicidade, `c_L(L) = c_L(0)` dá controle do limite na diagonal" — o candidato nunca passa k = L ao limite, logo a consequência falsa não é dedutível **do texto**; (ii) "fatoração `ω(fg) = ω(f)ω(g)` no regime de cluster" — o candidato não a afirma (ver §7.3) e o teste de sinais a refutaria; (iii) "`ω(f₀ f_{k e₂}) = c∞(k)`" (sem subtrair o produto das médias) — não afirmado: o enunciado carrega o truncamento completo. Sem alavanca.

**Veredito do eixo: PASS.**

---

## 9. Eixo 6 — Aditividade; o ponto central (PASS)

A fita pede: refazer de ponta a ponta o argumento de eventos; procurar circularidade entre convergência dominada, estimativa uniforme e continuidade no vazio; localizar onde entram suporte comum / convergência de probabilidade de cauda / disjunção; exibir sequência explícita que separe "cada evento tem um suporte finito" de "um único suporte finito para todos"; distinguir a conclusão de `hasSum_P_iUnion` de uma medida no espaço todo; delimitar o que falta para DLR, unicidade, gap, contínuo.

### 9.1 O argumento de ponta a ponta

`P := ω ∘ ind` (l. 161 de `LocalEventProbability.lean`). Fechamentos de `IsLocalEvent`: complementar, união e interseção finitas (l. 121–131), e união **contável sobre um único suporte comum** (l. 145) — restrição explícita e necessária (ver §9.3). `P_empty`/`P_univ` (l. 163/167) sem hsmall (são constantes, §7.3); `P_union_disjoint`/`P_compl`/`P_mono` (l. 182/190/199) sob regime, via álgebra de indicadores (`ind (A ∪ B) = ind A + ind B` para disjuntos) + `ω_add`/`ω_nonneg`.

O nó central é `tendsto_P_antitone_empty` (l. 247–271), continuidade no vazio para sequências antítonas de eventos locais num suporte comum. Reconstrução com a ordem dos quantificadores:

1. Dado ε > 0: `exists_R_of_pos64` com ε/2 fixa R tal que `K64·1·|s|·E(R) < ε/2` — aqui entram o suporte comum `s` e a cota uniforme C = 1 dos indicadores: **o mesmo** (s, d, C) serve para **todo** m, porque `Bs m` é local em `s` com caixa `d` para todo m;
2. fixa-se **um único** volume M₀ := 2(R+d)+2;
3. `tendsto_A_ind_antitone_empty` (l. 215–243) em M₀: DCT em volume **fixo**, dominado por `gibbsWeight` integrável (l. 219–220 usa o peso como majorante; a sequência `pull M₀ (ind (Bs m))` é antítona e → 0 pontualmente porque ⋂ Bs m = ∅) — este passo não menciona ω nem hsmall;
4. para m grande: `P(Bs m) ≤ |P(Bs m) − A_{M₀}(ind Bs m)| + A_{M₀}(ind Bs m) < ε/2 + ε/2`, onde o primeiro termo é a estimativa uniforme `abs_A_sub_ω_le` (Pedra 64, III) — válida em M₀ porque `2(R+d)+2 ≤ M₀` com igualdade.

**Verificação de circularidade (pedido central da fita):** as três pernas são independentes — (a) a convergência dominada é em volume fixo e não usa o limite termodinâmico; (b) a estimativa uniforme foi provada no eixo 3 sem usar eventos nem continuidade no vazio; (c) ω foi definido no eixo 4 sem usar este teorema. Nenhum ciclo. A ordem dos quantificadores é a legítima: R depende de ε (e de |s|, fixo); M₀ depende de R; o limite em m é tomado **depois**, com M₀ congelado — não há troca ilícita de limites, há a decomposição ε/2 + ε/2 com um volume testemunha. O suporte comum é **load-bearing** exatamente no passo 1: sem um único (s, d), o R não uniformiza em m e o argumento morre. O candidato não esconde isso — a hipótese `hBs : ∀ n, IsLocalEvent (Bs n) s` está no enunciado.

### 9.2 `hasSum_P_iUnion`: o que é e o que não é

`hasSum_P_iUnion` (l. 372–387): para `Bs` dois a dois disjuntos, todos locais **no mesmo suporte** `s` com caixa `d`, sob regime: `HasSum (fun n => P (Bs n)) (P (⋃ n, Bs n))`. Rota verificada: `hasSum_iff_tendsto_nat_of_nonneg` (precisa de `P_nonneg`, regime) reduz a `∑_{n<N} P(Bs n) → P(⋃ Bs)`; a identidade telescópica `∑_{n<N} = P(⋃) − P(tail N)` (l. 375–380, via `P_U_lt` por indução + `iUnion_eq_U_lt_union_tail` + disjunção cauda/união-finita); e `P(tail N) → 0` é `tendsto_P_antitone_empty` aplicado à cauda (antítona, interseção vazia por disjunção: `iInter_tail_empty`). A disjunção entra em dois lugares: na interseção vazia da cauda e na aditividade finita. A convergência da probabilidade de cauda entra como a perna (3)–(4) acima. Cada ingrediente localizado.

**Distinção pedida:** `HasSum (P ∘ Bs) (P (⋃ Bs))` é aditividade contável **restrita a uma família com suporte comum** — não é uma `MeasureTheory.Measure` sobre `Ω G`. Faltam para uma medida: mensurabilidade/σ-álgebra-alvo em `Ω G` (não construída), aditividade contável através de suportes variados (não provada — §9.3), e extensão (Carathéodory/Kolmogorov). O cabeçalho do módulo (l. 31) declara expressamente que nenhuma `Measure` é construída. O enunciado é honesto quanto ao próprio alcance.

### 9.3 A sequência separadora (pedido explícito)

Seja, no modelo de sinais a β = 0 com leituras de elos independentes, `B_n` = "o elo `(n • e dir0, dir0)` é o **primeiro** da fila com ρ = +1" (n = 0, 1, 2, …): `B_n = {U : ρ(U(ℓ₀)) = −1, …, ρ(U(ℓ_{n−1})) = −1, ρ(U(ℓ_n)) = +1}`. Cada `B_n` é local com suporte finito `s_n = {ℓ₀, …, ℓ_n}`; são dois a dois disjuntos; mas **não existe um único suporte finito** que carregue todos os `B_n` — a hipótese `hBs` de `hasSum_P_iUnion` falha para esta família. A rota do teorema, portanto, não se aplica. Isso **não** torna a conclusão falsa neste exemplo: em volume L, `P_L(B_n) = 2^{−(n+1)}` para n < L (independência), `P_L(⋃_{n<L} B_n) = 1 − 2^{−L}`, e os valores convergem para a soma certa `∑ 2^{−(n+1)} = 1`. Ou seja: a extensão para suportes variados é **não-provada, não falsa** — a hipótese de suporte comum é uma restrição real do método (a uniformização do passo 9.1.1), não um contorno de um falso teorema. Registro como delimitação de escopo, não como defeito.

### 9.4 O que falta para DLR, unicidade, gap, contínuo (delimitação)

- **DLR / medida de Gibbs em volume infinito:** faltam a extensão a uma medida no espaço produto e a verificação das equações DLR — nem a consistência de Kolmogorov entre volumes é enunciada aqui (ω dá um funcional sobre observáveis locais, não núcleos de especificação);
- **Unicidade do estado:** não reivindicada (e o módulo não a toca);
- **Gap de massa:** o que existe é o decaimento herdado `3·e^{48/113}·e^{−(k−1)/2}` para a correlação do limite (eixo 5) — falta a ponte desse decaimento para o enunciado espectral de `HasLatticeMassGap` (cuja delicadeza por instância foi objeto da errata 63-C1);
- **Contínuo:** inteiramente fora do escopo da pedra.

Nada disso é cobrado pelo escopo declarado da fita; registro para fixar a fronteira exata do que C estabelece.

**Veredito do eixo: PASS.**

---

## 10. Observações (sem impacto no veredito)

- **O1 — Confiança de compilação.** As saídas `#print axioms` ao final de cada módulo, as instâncias `NeZero` invocadas por `omega`/`inferInstance`, os fechamentos `simp`/`omega` e as alegações do log de build (135 módulos, 853 certificados ⊆ {propext, Classical.choice, Quot.sound}, sem `sorryAx`) são **declarações do construtor**, não saídas observadas por mim — sem toolchain Lean nesta revisão (§11). Nenhuma inconsistência sintática ou de aridade foi encontrada na leitura.
- **O2 — Positividade dos quadrados não nomeada.** `0 ≤ ω(f²)` para f local é derivável em três passos (`IsLocal.mul` + `ω_nonneg`, §7.3) mas não está enunciada. Cosmético; útil se uma pedra futura quiser Cauchy–Schwarz para ω.
- **O3 — O `d` de `exists_M0` é o raio da apresentação, não o observável.** O limiar depende da caixa que contém o suporte escolhido; como `ω_Tf` é incondicional, recentrar o observável antes de aplicar o teorema é livre e pode reduzir d. Refinamento disponível ao usuário do teorema, não defeito — o contraexemplo do eixo 3 mostra que alguma dependência geométrica é irremovível.
- **O4 — `ω_const`/`ω_one` sem hsmall.** Já provados pelo candidato sob regime reduzido (l. 301/310). Registro para que a dispensa de hsmall não seja relida como lacuna: constantes convergem exatamente, sem comparação entre volumes.

## 11. Limitações, veredito e encerramento

**Limitações desta revisão.** (i) **Sem execução Lean nesta revisão**: nenhuma verificação de tipos, defeq ou kernel foi executada; toda a conferência é leitura adversarial sobre os fontes e sobre a custódia. (ii) As assinaturas SSH dos commits estão presentes e **não autenticadas** (sem chave do autor disponível) — a identidade do candidato foi fixada por hash Git e manifesto, não por cadeia criptográfica de autoria. (iii) Alegações de build (contagem de módulos, conjunto de axiomas, ausência de `sorryAx`) não reproduzidas. (iv) A base S foi reconstruída offline a partir de `BASE/base63.pack` e conferida contra os objetos auditados na Pedra 63; nenhum acesso a rede ou a tags remotas.

**Veredito.** **PASS NO ESCOPO** para `C = 5c3ac0a7b9845ae575121fe7ce633053c8462c09` (filho único de `S = 509d79a3b75317bcdf9a197994815d8401d08571`): nos seis eixos da fita, nenhum defeito encontrado; quatro observações sem impacto (§10). A afirmação fortalecida testada no eixo 3 (limiar independente da geometria) é falsa — e o candidato não a afirma: o teorema enunciado está correto e seu limiar tem a forma necessária.

Original preservado byte a byte; nenhuma alteração, commit, push, PR, CI, tag, Release ou compartilhamento. Bytes e SHA-256 deste relatório são registrados fora do arquivo, na mensagem de entrega.

**HARD STOP.**
