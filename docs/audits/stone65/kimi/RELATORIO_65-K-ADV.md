# RELATORIO 65-K-ADV — Revisão adversarial da Pedra 65

**Candidato C:** `7beefe015f4cec81b0cb653385d5e12acacb77be` ("Stone 65: the unique infinite-volume probability of the Stone 64 local law")
**Base X:** `465911cca8bee600cb3a301a08a70068d2f22e0a` (snapshot `zenodo-v64`, recomposto de bytes de commit arquivados; pais anteriores a X reconhecidos como limite raso) — fixada pelo objeto de commit, não por tag.
**Fita:** `00_FITA_65-K-ADV.md` (pacote `PEDRA65_PARA_KIMI.zip`, SHA-256 `62097e76fbf40cb073b542b1dcb5219b893434584bb0e9c9ee1fe30bde7ca5bc`). Sete eixos de ataque + um desafio opcional; primeira passagem independente.
**Data da revisão:** 2026-12-17. Carimbos em **UTC+8** (horário do sandbox).
**Acesso anterior:** auditei as Pedras 63, 63-C1, 64 e 64-C1 (vereditos PASS NO ESCOPO, com uma errata de precisões emitida sobre o meu parecer da 64). Não consultei o construtor nem a QA1.
**Modalidade:** leitura adversarial integral; **sem execução Lean nesta revisão** (sem toolchain no sandbox). Os `#print axioms` do fonte foram tratados como comandos, não como saídas observadas; as alegações da mensagem de commit (164 declarações, axiomas ⊆ {propext, Classical.choice, Quot.sound}, 0 sorry, 0 warnings) não são reproduzíveis aqui e ficam como declaração do construtor — exceto a contagem 164, que conferi (§2). Nenhuma alteração ao candidato, nenhuma integração, nenhuma publicação.

---

## 1. Custódia (todas as verificações passaram)

1. **Manifesto:** 35/35 itens OK (conteúdo SHA-256 e cobertura exata — 36 arquivos = 35 listados + o próprio manifesto). **CRC:** `unzip -t` sem erros.
2. **Reconstrução Git** (rota manual, equivalente ao utilitário `reconstruir.py`, cujo código li antes — mesmos passos, sob meu controle, sem executar scripts recebidos): `index-pack` de `BASE/base64.pack` (3.892.835 bytes, hash conferido), marcador shallow em X, `refs/auditoria/base64` = X; `bundle verify` → "is okay" (requer X; head único `refs/heads/stone65` = C); `bundle unbundle`; `checkout --detach C`; **pai único de C = X** (`%H %P %T` conferido); `fsck --full --no-reflogs` limpo; sem remote; árvore limpa.
3. **Árvores:** raiz C `10d830782e01…`, Phase3 C `816b73db496f…`, LatticeGauge C `9fe448878a2b…`; raiz X `f2ff6e0d2250…`, Phase3 X `84e0553c2890…`, LatticeGauge X `760b926a13be…` — as seis **recomputadas em Python** (basenames, modos 040000→40000) e conferidas contra `git rev-parse` no nível correspondente: 0 divergências, batendo com CUSTODIA.md.
4. **Diff:** reconstruído com `core.abbrev=7`, byte-idêntico a `GIT/stone65_candidate.diff` (94.260 bytes). `--numstat`: cinco módulos novos (+247, +290, +367, +303, +393) e `lakefile.toml` ±1 — total **+1.601/−1**, como declarado. `--name-status`: cinco **A** (adições modo **100644**) e um **M** no lakefile; o hunk do lakefile é uma linha acrescentando exatamente os cinco globs, na ordem de dependência (WindowMarginals → MeasureExtension → CoverCompactness → InfiniteMeasure → IntegralRepresentation). **Nenhum outro caminho alterado**: as 135 unidades preexistentes estão intactas; `.github` idêntico nos dois (`657f1fd0954d…`); inventário `ls-tree -r`: 331 → 336.
5. **Identidade das cópias:** FONTES == checkout para os seis arquivos (`cmp`); LEITURA/candidato (5 .txt) e LEITURA/base64 (17 .txt) == `git show` do rev correspondente. `lake-manifest.json` inalterado (`c376bbe93b…`, mesmo pin de Mathlib `9837ca9d…` desde a Pedra 58; toolchain v4.15.0).
6. **Continuidade com a Pedra 64 (ponto de atenção, resolvido):** X **não é** o objeto de commit que auditei na Pedra 64 (`5c3ac0a7…`); é o snapshot `zenodo-v64` recomposto. Confrontei os cinco módulos 64 em X com os blobs auditados: quatro são **byte-idênticos** (LocalObservableDomain `ad7a2de8…`, LocalWindowComparison `64a65ae0…`, LocalSquareCorrelation `d9c817d0…`, LocalEventProbability `03b7f423…`); LocalExpectationLimit tem blob `5a1e8932…` e difere do auditado (`2107ab59…`) por **exatamente um caractere na linha 435**: o comentário "support translated by `−v`" virou "`+v`" — precisamente a correção cosmética que a minha `ERRATA_64-K-ADV-C1` (item 1c) apontou. O conteúdo matemático de X é, portanto, o que já passou na minha auditoria da 64; a divergência de objeto é fato de continuidade declarado, não falha de identidade (os hashes alvo de C e X conferem com CUSTODIA; a fita manda parar em divergência de identidade do objeto, que não ocorreu).
7. **Commit:** autor Claude <noreply@anthropic.com>, epoch 2026-12-17 20:49:02 +0000; assinatura SSH **presente, não autenticada** (nível L3 — sem `allowedSignersFile`; presença não é autenticação). Co-autoria declarada (Claude Fable 5.1).

## 2. Material efetivamente lido

**Integral, linha a linha, na ordem de dependência:** LocalWindowMarginals.lean (393/393), LocalMeasureExtension.lean (303/303), LocalCoverCompactness.lean (247/247), LocalInfiniteMeasure.lean (290/290), LocalIntegralRepresentation.lean (367/367) — 1.600 linhas.

**Interfaces da v64 verificadas nos pontos de uso** (checkout, blobs auditados na 64): `IsLocalEvent` + fechamentos e `isLocal_ind` (64-V l.96–110); `P`, `P_empty`, `P_univ`, `P_union_disjoint`, `P_mono`, `P_nonneg`, `P_le_one`, `hasSum_P_iUnion`, `tendsto_P_antitone_empty` (64-V); `IsLocal` + `add`/`mul`/`smul`/`const`/`mono` (64-III l.78–105 e 64-I l.59), `exists_box` (64-I l.70), `InBoxZ`; `ω`, `ω_const`, `ω_add`, `ω_smul`, `abs_ω_le`, `ω_congr`, `ω_Tf` (64-III l.277–433, incl. a contabilidade de instâncias da errata 64-C1 — `ω_Tf` retém `SigmaFinite`, omite o resto); `T`/`Tf` (64-III l.355–358); `fZ`, `isLocal_fZ` (64-IV l.56–76), `ω_fZ_corr` (64-IV l.174), `SquareCorrelation.cinf` (63-V, auditado).

**Interfaces Mathlib (registro de confiança de compilação, não verificadas contra a fonte fixada):** `cylinder`/`measurableCylinders`/`generateFrom_measurableCylinders`, `Finset.restrict`/`restrict₂` (+ `measurable`, `continuous`, `restrict₂_comp_restrict`), `Measure.ofMeasurable`, `IsProjectiveMeasureFamily`/`IsProjectiveLimit` (`.unique`, `.isProbabilityMeasure`, `.measure_cylinder`), `OuterMeasure.ofFunction` (+`_caratheodory`, `+_le`, `.toMeasure`, `toMeasure_apply`), `measure_add_measure_compl`, `Set.exists_isOpen_lt_add` (regularidade de medida finita em espaço metrizável), `isCompact_univ.elim_finite_subcover`, `MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated`, `Function.extend` + `MeasurableEmbedding.measurable_extend` + `Function.Injective.extend_apply`, `tendsto_measure_iInter_atTop`, `Memℒp.of_bound`, `norm_integral_le_of_norm_le_const`, `integral_finset_sum`/`integral_mul_left`/`integral_indicator_one`/`integral_sub`, lemas `ENNReal.*` (`ofReal_*`, `summable_toReal`, `tsum_toReal_eq`, `add_lt_add_left`, `add_tsub_cancel_of_le`, `exists_pos_sum_of_countable'`). Os nomes e as formas de uso são os padrões que conheço da biblioteca; a verificação defeq/kernel não foi executada (§12).

**Higiene:** os cinco módulos sem `sorry`/`native_decide`/`set_option`/`axiom`/`admit` (única ocorrência por módulo: a própria declaração de higiene do cabeçalho). **Contagem de `#print axioms`: 50+36+20+27+31 = 164** — um por declaração, batendo com a alegação da mensagem de commit (a contagem é verificável por mim; o conteúdo das saídas, não).

## 3. Veredito global e tabela por eixo

**PASS NO ESCOPO** para C. Nenhum defeito encontrado nos sete eixos; o desafio opcional foi produzido (§6.4) e atinge o argumento apressado, não o raciocínio real. Quatro observações sem impacto (§11).

| Eixo | Objeto | Veredito |
|---|---|---|
| 1 — dados suficientes (Ω, cilindros, ν, projetividade) | LocalWindowMarginals | PASS |
| 2 — onde some a massa (P→w→q→mstar→lam) | LocalMeasureExtension | PASS |
| 3 — ataque central: o código binário | LocalCoverCompactness | PASS |
| 4 — unicidade de quê | LocalInfiniteMeasure (E) | PASS |
| 5 — janelas que escapam | LocalInfiniteMeasure (F1) | PASS |
| 6 — translações | LocalInfiniteMeasure (F2) | PASS |
| 7 — representação integral | LocalIntegralRepresentation | PASS |

---

## 4. Eixo 1 — Os dados são suficientes? (LocalWindowMarginals) (PASS)

**Ω, coordenadas, σ-álgebra.** Ω G = ZLink → G com `MeasurableSpace.pi` (a estrutura produto já existente desde a 64-I — a mesma da minha errata 64-C1, item 4a). Coordenadas: os elos `ZLink = ZSite × Dir`. Janela: `Win G s = (i : s) → G`; projeção `proj s = Finset.restrict`; cilindro = `cylinder` de Mathlib.

**As duas direções, refeitas.** (i) Cilindro com base mensurável é local na janela (`isLocalEvent_cyl`, l.97–103): mensurabilidade por `MeasurableSet.cylinder`; dependência porque configurações que concordam em s têm a mesma projeção (`proj_eq_of_agree`). (ii) Todo evento local em s é cilindro sobre s com base mensurável (`eq_cyl_base`, l.150–155): a base é selecionada por **preenchimento** — `fill s` (copia dentro de s, põe `1` fora) é **seção** de `proj s` (`proj_fill`, l.122: `proj s (fill s x) = x`), e `base s A := fill s ⁻¹' A` é mensurável por `measurable_fill` (cada coordenada é ou projeção ou constante). A igualdade `A = cyl s (base s A)` sai do bicondicional `depends` aplicado a U e `fill s (proj s U)` — que concordam em s (`fill_proj_agree`). **Nenhuma inversa na direção errada:** usa-se a seção (direção `proj ∘ fill = id`), nunca uma suposta inversa de `proj`; `fill` não precisa ser inversa à direita de nada. Consequências `isLocalEvent_iff_exists_cyl`, `loc_iff_mem_measurableCylinders` e `generateFrom_loc` (os eventos locais geram a σ-álgebra produto) verificadas na mesma rota.

**A definição de ν e sua classe de bases.** `ν μm hR s := Measure.ofMeasurable (fun S _ => w (cyl s S)) …` (l.258–266): a função é aplicada a **toda** base mensurável S de `Win G s` — a aditividade exigida por `ofMeasurable` é só sobre uniões enumeráveis disjuntas de mensuráveis **na mesma janela**, e é exatamente `w_iUnion_same` (l.247–255), a ponte via `hasSum_P_iUnion` da 64 (suporte comum) — cilindros sobre s de bases disjuntas são disjuntos (preimagem por `proj s`). `ν_isProbabilityMeasure` via `cyl_univ` + `w_univ`; `ν_base`: todo evento local tem a massa que sua marginal dá à própria base.

**Tentativas de quebra (quatro, pedidas pela fita):**
- **Janela vazia.** `Win G ∅` é o tipo unitário (função de ∅); suas únicas partes mensuráveis são ∅ e univ, com pesos 0 e 1 (`cyl_empty`/`cyl_univ` + `w_empty`/`w_univ`). `ofMeasurable` e a probabilidade fecham sem exceção. Sem quebra.
- **Duas janelas incomparáveis** (s ⊄ t, t ⊄ s): a projetividade (`isProjectiveMeasureFamily_ν`, l.302–307) só quantifica pares comparáveis — e basta: a compatibilidade na interseção segue pelo aumento comum `s ∪ t` (a restrição compõe, `Finset.restrict₂_comp_restrict` dentro de `cyl_restrict₂`, l.296–298). Mais forte: **w não depende da janela** — `w A = ofReal (P A)` é global (P vem de ω sobre o indicador, indiferente à apresentação). Logo duas apresentações do mesmo evento nunca divergem: a consistência é estrutural, não uma tese.
- **Contagem repetida.** Impossível pelo mesmo motivo: o peso de um evento é definido uma única vez, via P; janelas maiores só mudam a base do cilindro, não o valor (`ν_base` é igualdade, não definição nova por janela).
- **Duas leis com as mesmas marginais de um elo e correlações opostas.** Não quebra: `ν s` para |s| = 2 já separa as duas leis; o candidato nunca afirma que marginais de um elo determinam a família — a unicidade (eixo 4) é entre medidas compatíveis com **todas** as janelas, e o cabeçalho do módulo IV diz expressamente que as leis de um elo só não determinam nada.

**Veredito do eixo: PASS.**

## 5. Eixo 2 — Onde poderia desaparecer a massa? (LocalMeasureExtension) (PASS)

**A cadeia P → w → q → mstar → lam, com custo direto e medida separados.** `w` totaliza P (`ofReal`; significativo em eventos locais, onde o regime dá `P_nonneg`). `q A := if Loc A then w A else ⊤` (l.90–91) — **custo** de cobertura: conjuntos não-locais pagam ⊤, o que torna inútil qualquer cobertura que os contenha (em `one_le_mstar_univ`, l.206–210: o termo ⊤ já ≥ 1 via `ENNReal.le_tsum`). `mstar := OuterMeasure.ofFunction q (q_empty)`; `lam := mstar.toMeasure (pi_le_caratheodory)`.

**O corte por A e o ramo não-local.** `q_split` (l.148–154): para T local, `T∩A` e `T\A` são locais (fechamentos de `Loc`, l.59–68 — janelas unem) e a igualdade exata `w(T∩A) + w(T\A) = w T` fecha por união disjunta; para T **não-local**, `q T = ⊤` e `le_top` resolve sem precisar de informação alguma. É o ramo certo: a desigualdade de Carathéodory só precisa de conteúdo onde o custo é finito.

**Sentido da inclusão entre σ-álgebras.** Cada evento local é Caratéodory-mensurável (`carath_of_loc`, via `OuterMeasure.ofFunction_caratheodory` + `q_split`); como os locais geram a σ-álgebra produto (módulo I), `pi ≤ caratheodory` (`generateFrom_le`) — e `lam` é a medida induzida na σ-álgebra grande, restrita à produto. Direção correta (não a inversa).

**A passagem do ínfimo sobre coberturas para a desigualdade.** `one_le_mstar_univ` (l.198–210): `mstar univ = ⨅_{t cobre} ∑' q (t n)`; mostra-se `1 ≤ ∑' q (t n)` para **toda** cobertura — por `Cover` quando todos os termos são locais, e trivialmente quando algum não é. A direção (`le_iInf₂`) é a correta: minorar o ínfimo minorando cada candidato.

**Igualdade local a partir só do limitante superior?** É exatamente aqui que a massa poderia sumir — e o candidato não a perde por acidente: `lam_le_w` dá apenas `lam A ≤ w A` (o ínfimo pode cair; o cabeçalho declara "mass may be lost at this stage"). A igualdade `lam_loc` (l.223–236) usa o truque do **complemento**: `lam A ≤ w A`, `lam Aᶜ ≤ w Aᶜ` (Aᶜ é local pelo fechamento), `lam A + lam Aᶜ = 1` (medida + `lam_univ`, que **precisa de Cover**) e `w A + w Aᶜ = 1` forçam a igualdade — sem Cover, `lam univ < 1` seria possível e o argumento morreria. Testei a variante sem Cover: ela não é afirmada em lugar nenhum. O ponto exato onde a massa é recuperada é `lam_univ = 1`.

**Inventário pedido pela fita.** Precisa do complemento: `lam_loc`. Assume `Cover`: `one_le_mstar_univ`, `lam_univ`, `lam_isProbabilityMeasure`, `lam_loc`, `isProjectiveLimit_lam`. Prova `Cover`: o módulo III (código) e `cover_of_projectiveLimit` (de uma medida existente). Equivalente à existência: `cover_iff_exists_projectiveLimit` (l.257–260). **Premissa circular?** Nenhuma: `Cover` nunca é assumida para provar a si mesma; o critério não é usado na construção de `lam`; `cover_of_projectiveLimit` só entra na conversa quando um limite projetivo já existe por outra via. **Editorial vs assinatura:** o cabeçalho chama `lam` de probabilidade só sob `Cover` e diz que o critério não prova `Cover` — confere com os enunciados.

**Veredito do eixo: PASS.**

## 6. Eixo 3 — Ataque central: o código binário (LocalCoverCompactness) (PASS)

Reconstruí `cover_of_code` (l.122–187) passo a passo, sem pressupor medida global:

1. **Setup por contraditação:** `W := ∑' w (As n) < 1`; `W ≠ ⊤` (`ne_top_of_lt`); `1 − W > 0` e finito. Janelas e localidades escolhidas por `choose` a partir de `Loc`.
2. **Erro somável:** `δ n > 0` com `∑' δ < 1 − W` (`ENNReal.exists_pos_sum_of_countable'`).
3. **Ampliação:** cada base decodificada `decW ⁻¹' (base sₙ Aₙ)` — mensurável (decW mensurável ∘ base mensurável) e de custo **finito** `ρ = w Aₙ ≤ 1` (`ρ_decW_preimage`, l.114–118) — é ampliada a um **aberto** `O n` do espaço de códigos da janela com `ρ (O n) < w (A n) + δ n` (`exists_isOpen_lt_add`).
4. **Cobertura do compacto de códigos:** os cilindros abertos `Ucode n` cobrem todo `ZLink → Bits`; subcobertura finita `t` por compacidade (`isCompact_univ.elim_finite_subcover`).
5. **Pullback e pagamento:** `D n := cyl (s n) (encW ⁻¹' (O n))` são eventos **locais** (base mensurável: aberto → mensurável; encW mensurável) que cobrem Ω G; `w (D n) = ρ (O n)` (l.169–171); `1 ≤ Σ_t w (D n)` pela subaditividade finita (D0 do módulo II); e a aritmética `1 ≤ Σ_t (w Aₙ + δ n) ≤ W + ∑'δ < W + (1−W) = 1` fecha a contradição.

**Os ataques pedidos, um a um:**

- **Imagem própria e bits fora da imagem.** Tome `y : ZLink → Bits` fora da imagem de `encAll` (algum `y(l)` fora de `range b`). Quem garante que y é coberto? `decAll c y` — a **decodificação** — é uma configuração honesta de Ω G porque `r : Bits → G` é **total**; `hcov` se aplica a ela, e o passo 4 mostra `y ∈ Ucode n` para o n que cobre `decAll y` (via `proj_decAll` + `eq_cyl_base` + `mem_cyl`). **A imagem de b não precisa ser fechada** — e nem sequer ser o espaço inteiro: a estrutura `Code` declara (l.50) que `b ∘ r = id` **não** é exigida; só a inversa à esquerda `r (b g) = g` importa. Os códigos fora da imagem decodificam para algo — é o mecanismo inteiro da prova.
- **Qual medida é regular, em qual espaço.** `ρ s = (ν s).map (encW s)` — o empurrão da marginal ν (medida genuína, construída no módulo I, antes de qualquer objeto global) para `Win Bits s`, produto **finito** de `Bits` compacto metrizável, logo metrizável; medidas finitas em espaços metrizáveis são (externamente) regulares. A regularidade vive no **espaço de códigos**, não em Ω G: nada do objeto em construção é pressuposto. Sem circularidade.
- **A subcobertura é dos eventos originais ou de outros?** De **outros**: os D n são **ampliações** dos eventos originais (mesmas janelas, bases maiores `encW ⁻¹' O n ⊇ base`). O pagamento usa os pesos certos — `w (D n) = ρ (O n) < w (A n) + δ n` — e a subaditividade finita (que não pede disjunção) é aplicada aos D n. A resposta honesta à pergunta da fita: a prova **não** extrai subcobertura dos eventos originais — constrói uma cobertura finita de eventos ampliados e paga a conta com folga δ.
- **Extremos.** W = 0: `1 − W = 1`, mesma contradição. W → 1⁻: δ encolhe junto (`∑'δ < 1 − W`), sem divisão por zero em lugar nenhum. W = ∞ (⊤): impossível sob a negada (`hlt : W < 1` ⇒ `W ≠ ⊤`, usado em `add_lt_add_left` — o uso de finitude está localizado e justificado). Custos zero: excluídos porque `δ n > 0` em todo n (a ampliação exige ε ≠ 0). Sobreposições: nenhuma disjunção é usada em lugar nenhum — D0 lida com sobreposição; a ampliação não precisa preservar disjunção.
- **Inversas e finitude em ℝ≥0∞.** Inversa à esquerda: `c.left` usada em `decW_encW`, `encW_preimage_decW_preimage` (a contabilidade exata `ρ (decW ⁻¹' base) = w A`) e `hinj.extend_apply` em `exists_code`. Finitude: `measure_ne_top` (ρ é medida finita), `hWtop` (para `add_lt_add_left`), `add_tsub_cancel_of_le` (W ≤ 1) — cada uso localizado; nenhum `toReal` aparece no módulo.
- **Hipóteses de `exists_code` e o ponto de preenchimento.** `[StandardBorelSpace G]` dá separação enumerável → `b` mensurável injetiva (Mathlib); `r := Function.extend b id (fun _ => g₀)` estende a inversa sobre a imagem pela constante `g₀` fora dela — o **ponto de preenchimento é arbitrário** e não afeta a inversa à esquerda (`extend_apply` só precisa da injetividade); a mensurabilidade vem de `MeasurableEmbedding.measurable_extend`. Aplicação a grupos: `cover_of_standardBorel` instancia `g₀ := 1` (a unidade do grupo — coerente com o `fill` do módulo I). Nenhuma hipótese escondida: o teorema final (`Cover`) não menciona o código.

**Veredito do eixo: PASS.**

### 6.4. Desafio opcional — a cobertura sem subcobertura finita

**Construção concreta.** Seja G = ℤ (enumerável infinito, σ-álgebra discreta — boreliana padrão, grupo). Eventos `A n := {U : Ω ℤ | U(ℓ₀) = n}` para n ∈ ℤ (reindexáveis por ℕ): cada um é cilindro sobre a janela de um elo (local, mensurável — singleton é mensurável na discreta); são dois a dois disjuntos; e `⋃ n, A n = Ω ℤ` (toda configuração tem algum valor em ℓ₀). **Nenhuma subfamília finita cobre:** uma subfamília finita só cobre configurações cujo valor em ℓ₀ está num conjunto finito de inteiros.

**Por que atinge o argumento apressado e não o raciocínio real.** O argumento apressado compactificaria o espaço errado: Ω ℤ **não é compacto** (ℤ não é compacto), e mesmo num compacto, os eventos A n não são abertos na topologia relevante — a premissa "toda cobertura enumerável por eventos locais tem subcobertura finita" é simplesmente falsa, como o exemplo mostra. A prova real não comete nada disso: ela compactifica o **espaço de códigos** `ZLink → Bits` (compacto por Tychonoff, qualquer que seja G), cobre-o com os cilindros **abertos ampliados** (a regularidade é o que compra a abertura), e só então extrai a subcobertura finita — de eventos **ampliados**, não dos originais. O meu exemplo vive exatamente na lacuna entre as duas frases: a família {A n} tem peso total 1 (disjunta, cobre — e no modelo produto independente sobre ℤ, `w (A n)` são as massas pontuais da lei de um elo), satisfaz `Cover` com folga, e nunca teria subcobertura finita. O exemplo não toca a prova; confirma que a rota via ampliação aberta é a única disponível — e é a que o candidato segue.

---

## 7. Eixo 4 — Unicidade de quê? (PASS)

**Tabela de implicações (pedida pela fita), reconstruída dos enunciados:**

| Hipótese | O que se obtém | Onde |
|---|---|---|
| Regime apenas | `lam` é medida na σ-álgebra produto; `lam_le_w` (sem igualdade); critério `Cover ↔ ∃` limite projetivo | II (C2, C4, C) |
| + `Cover` | `lam univ = 1` → probabilidade; `lam_loc` (lei local exata); `lam` é limite projetivo | II (C3) |
| + `Code G` (sem standard Borel) | `Cover`; logo tudo acima + `existsUnique_of_code` | III (D1), IV (E) |
| + `[StandardBorelSpace G]` | `cover_of_standardBorel`; `muInf := lam` tem a lei local, é probabilidade, `existsUnique_measure` | III (D2), IV (E) |
| `HasLocalLaw μ` (qualquer μ, sob regime) | `μ` é probabilidade; **duas tais medidas coincidem** (`HasLocalLaw.unique`) | IV (E) |

**Definição, normalização, unicidade — separadas.** `muInf μm hR := lam μm hR` (l.106) é **construção, não escolha**: a normalização vem de `lam_univ` (que pede `Cover`, vinda do código/standard Borel — não enfiada na definição); a unicidade (`HasLocalLaw.unique`, l.74–77) é entre **todas as medidas compatíveis com toda a lei local** (= todos os limites projetivos das marginais, por `hasLocalLaw_iff_isProjectiveLimit`), via o lema de unicidade de limites projetivos de Mathlib — nada menos que a unicidade π-λ usual sobre cilindros, nada mais (não é unicidade entre estados de Gibbs).

**Dependência escondida de código ou de preenchimento?** Nenhuma: `eq_muInf_of_hasLocalLaw` (l.137–139) identifica **qualquer** medida com a lei local a `muInf` — o código e o ponto `g₀` são testemunhas existenciais da desigualdade de cobertura e desaparecem do enunciado final; `muInf_map_T` (eixo 6) é outro consumidor dessa mesma identificação.

**Tentativa de deduzir DLR / unicidade de Gibbs (pedida pela fita).** Revistos os cinco módulos: não há expectativa condicional, especificação, núcleo ou propriedade de Gibbs em nenhum enunciado. A lei local fixa probabilidades de **cilindros**; DLR exigiria identificar as condicionais de μ∞ com a especificação de Gibbs — ponte **inexistente** aqui (não é uma lacuna escondida: o cabeçalho do módulo IV e a mensagem de commit declaram expressamente "no Gibbs or DLR property, no uniqueness among Gibbs states, no independence of boundary conditions"). O que a pedra entrega é exatamente o que o título diz: a única probabilidade na rede inteira que estende a lei local — não a classificação de estados de Gibbs.

**Veredito do eixo: PASS.**

## 8. Eixo 5 — Janelas que escapam (PASS)

**A família separadora (minha, externa a C — a mesma da errata 64-C1, §4b).** `B n` = "o primeiro ρ = +1 da fila ocorre exatamente no elo ℓ_n" (modelo de sinais a β = 0): cada `B n` é local no seu próprio suporte `s_n = {ℓ₀,…,ℓ_n}`; disjuntos dois a dois; nenhum suporte finito comum serve; a união não é local em janela nenhuma.

**Qual igualdade o candidato demonstra para essa família.** `HasLocalLaw.measure_iUnion_local` (IV, l.153–158): para eventos locais disjuntos com **janelas variáveis** `s : ℕ → Finset ZLink`, `μ (⋃ Aₙ) = ∑' ofReal (P (Aₙ))` — **a união medida por μ, local ou não**. É apenas a aditividade enumerável da medida μ (`measure_iUnion`, pedindo mensurabilidade de cada termo — têm-na) mais a lei local termo a termo. Para a minha família: `μ (⋃ Bₙ) = ∑' ofReal (P (Bₙ))` — a lacuna que o meu parecer da 64 (§9.3) registrou como "não-provada, não falsa" está agora **fechada** para qualquer medida com a lei local (e o modelo de sinais, discreto enumerável, é standard Borel: `muInf` serve). Registro: o meu cálculo externo da 64 previu os valores certos; a pedra os torna teorema.

**A expressão total injustificada (identificada como a fita pede).** `P (⋃ Bₙ)` — escrevível por totalidade (ω é total sobre qualquer função), mas **sem justificativa**: a união não é local, nenhum teorema da 64 controla ω nesse ponto (a convergência exige localidade do indicador). O candidato **nunca a escreve**: em `measure_iUnion_local` o lado esquerdo é `μ (⋃ …)`, não `w`/`P`; as versões com peso (`w_iUnion`, l.162–167) e real (`hasSum_P`, l.170–182) exigem explicitamente `hU : IsLocalEvent (⋃ n, As n) t` — a hipótese que justifica. A disciplina é exata.

**A passagem à soma real e os perigos de toReal em ∞.** `hasSum_P`: primeiro `∑' w ≠ ⊤` (porque iguala `w (⋃) ≠ ⊤` por `w_ne_top`), depois `ENNReal.summable_toReal`, depois `tsum_toReal_eq` (cada termo ≠ ⊤) e só então `toReal_w` termo a termo (regime + localidade de cada `As n`). Cada guarda de finitude está presente; toReal nunca é aplicado a ⊤.

**Continuidade na interseção vazia.** `HasLocalLaw.tendsto_P_antitone` (l.186–198): eventos locais **decrescentes** com janelas variáveis e interseção vazia → `P (Aₙ) → 0`, via a continuidade da medida por cima (`tendsto_measure_iInter_atTop` — a mensurabilidade e o termo finito inicial estão nos argumentos) e `toReal`. As janelas **não** precisam ser crescentes nem aninhadas — só os eventos, decrescentes; não há confusão entre "janelas declaradas crescentes" e dependência real (a fita alertava exatamente para isso). Isto generaliza o `tendsto_P_antitone_empty` da 64 (que exigia suporte comum para uniformizar o erro): aqui a medida construída faz o trabalho que o argumento ε/2 fazia.

**Veredito do eixo: PASS.**

## 9. Eixo 6 — Translações (PASS)

**A ação e o sinal do transporte, em coordenadas.** `T v U l = U (l.1 + v, l.2)` (64-III l.355). `isLocalEvent_preimage_T` (l.216–224): `U ∈ T v ⁻¹' A ↔ T v U ∈ A`, e `T v U` lê em `l` o valor `U (l.1 + v, l.2)` — logo a pertinência depende dos valores de U em `{(l.1 + v, l.2) : l ∈ s}` = **s transladado por +v**, exatamente a janela enunciada (`s.image (fun l => (l.1 + v, l.2))`). Confere com `IsLocal.Tf` da 64 (suporte +v) e com o comentário corrigido da minha errata 64-C1 (a base X já traz o "+v" na l. 435 do módulo III — ver §1.6). **Deslocamento misto** (componentes de v com sinais mistos): `l.1 + v` é adição componente a componente em ℤ⁴; nenhum caso especial; testado mentalmente com v = (−2, 3, 0, −1): cada elo vai para o elo transladado, direção preservada. **Troca imagem/pré-imagem?** Nenhuma: `HasLocalLaw.map_T` usa `Measure.map_apply` (`(μ.map (T v)) A = μ (T v ⁻¹' A)`) — pré-imagem, como manda a definição de pushforward. **Dependência do tamanho da caixa?** Nenhuma: a janela apenas translada (o enunciado declara "sufficient window, not claimed minimal" — honesto: a imagem pode nem ser minimal e não importa).

**Separação pedida.** `HasLocalLaw.map_T` (l.241–245): para **qualquer** medida com a lei local, o pushforward por `T v` tem a lei local — prova: `μ (T v ⁻¹' A) = ofReal (P (T v ⁻¹' A))` (lei local aplicada ao evento pré-imagem, local na janela transladada) `= ofReal (P A)` por `P_preimage_T`. `muInf_map_T` (l.249–251): instância a `muInf` (que tem a lei local sob `[StandardBorelSpace G]`) e conclui por **unicidade** (`eq_muInf_of_hasLocalLaw`). O que se obtém **só por igualdade de sequências**: `P_preimage_T` (l.235–237) — `ind (T v ⁻¹' A) = Tf v (ind A)` (igualdade pontual, `rfl` após unfold) e `ω_Tf` (igualdade das sequências `Aseq`, das instâncias estruturais apenas: o `omit` mantém `Group`/`MeasurableSpace`/`SigmaFinite`, dispensa o regime — a mesma contabilidade da errata 64-C1, item 3b). O que **requer construir a medida e identificá-la**: `muInf_map_T` — e aí está a resposta à pergunta da fita: a invariância de `muInf` é teorema sobre a medida construída, herdada da invariância de ω (que veio de `A_Tf`/`gibbsExpectation_translate` no toro — interface auditada na 64) e transferida por unicidade. **Invariância da lei de base μm?** Não é usada nem necessária em nenhum ponto — o cabeçalho declara e os enunciados confirmam: a invariância nasce da translação simultânea das configurações, não de simetria de μm.

**Veredito do eixo: PASS.**

## 10. Eixo 7 — Representação integral (PASS)

**Aproximações por piso, refeitas.** `stepF ε f = ε·⌊f/ε⌋` (l.50). `stepF_le` (`Int.floor_le`: `ε⌊f/ε⌋ ≤ ε(f/ε) = f`); `lt_stepF_add` (`Int.lt_floor_add_one`: `f < stepF + ε`); logo `|f − stepF| ≤ ε` (l.74–78). **Valores negativos:** o piso inteiro trata o sinal (arredonda para baixo também nos negativos); a faixa de índices `idx ε C = Icc ⌊−C/ε⌋ ⌊C/ε⌋` cobre os dois lados (`floorIdx_mem_idx`: de `−C ≤ f ≤ C` divide por ε > 0 preservando a ordem). **C = 0:** `|f| ≤ 0 ⇒ f ≡ 0`, `idx ε 0 = {0}`, `stepF = 0` — nenhum caso especial necessário, como o cabeçalho declara (verificado). **ε > 0:** usado em toda divisão e no `hε.ne'`/`positivity`. **Mensurabilidade:** `Int.floor` mensurável; `measurable_stepF` via enumeração de ℤ; os conjuntos de nível são **locais na mesma janela** (`isLocalEvent_level`: mensuráveis por pré-imagem de singleton; dependência herdada de f). **Integrabilidade de todas as funções relevantes:** f e stepF são limitados mensuráveis contra medida finita (`integrable_of_bound` via `Memℒp.of_bound`); os indicadores por `integrable_const.indicator`; `integral_finset_sum` recebe integrabilidade de cada parcela. **Nenhuma integral de não-integrável e nenhum `limUnder` sem convergência:** ω entra só com o regime da 64.

**As duas parcelas do erro (confirmadas).** (i) lado da integral: `|∫f − ∫stepF| ≤ ε` por `norm_integral_le_of_norm_le_const` com `μ univ = 1` (probabilidade via a lei local); (ii) lado do ω: `|ω f − ω(stepF)| ≤ ε` por `abs_ω_le` sobre o erro local de cota ε (`isLocal_sub_stepF`). E a cola `∫stepF = ω(stepF)` (`integral_stepF_eq_ω`): a integral da combinação finita de indicadores é a combinação dos valores P dos níveis (lei local em cada nível), e ω da mesma combinação por `ω_finset_sum` + `ω_smul` (escalares dos dois sinais, regime). O ε/4 final: se `∫f ≠ ωf`, tome ε = |∫f − ωf|/4 > 0; as duas parcelas mais a cola dão `|∫f − ωf| ≤ 2ε = |∫f − ωf|/2` — contradição (l.268–287). Limpo.

**Conclusão e seus limites exatos.** `integral_eq_ω` e `integral_muInf`: para observável **local limitado mensurável** (IsLocal f s C), `∫ f ∂μ = ω f` (qualquer μ com a lei local; em particular μ∞ sob standard Borel). Nada é afirmado para observáveis não-locais; nada sobre condicionais de Gibbs — limite de médias locais não é existência de todas as condicionais (a fita mandava não confundir; o candidato não confunde: o cabeçalho delimita "bounded measurable observables reading finitely many links").

**A ponte para a 63 (conferida peça a peça).** `integral_muInf_fZ_corr` (l.320–329): o produto é lido **na mesma configuração** (`fZ χ 0 U * fZ χ (k • e dir2) U` — um único U), o produto é local na janela-união (`IsLocal.mul` da 64); a centragem é a herdada de `ω_fZ_corr` (a correlação truncada da 63/64 — o mesmo enunciado que auditei); **k ≥ 1** (`hk : 1 ≤ k`, domínio de `cinf` — em k = 0 seria a variância e `cinf` não é estendido: o cabeçalho declara, coerente com a errata 63-C1); **ordem dos limites:** a medida μ∞ já existe quando a integral é calculada — não há troca de limite com integral, só a identificação dos valores via a lei local.

**Veredito do eixo: PASS.**

---

## 11. Observações (sem impacto no veredito)

- **O1 — Confiança de compilação.** Os nomes/enunciados Mathlib usados (listados em §2), as instâncias encontradas por typeclass inference (ex.: regularidade de medida finita em metrizável, compacidade do produto), os fechamentos `simp`/`ring`/`omega`/`positivity` e as saídas `#print axioms` são declarações do construtor ou uso padrão da biblioteca — sem toolchain Lean nesta revisão, não os verifiquei contra a fonte fixada. A contagem 164 de `#print axioms` (uma por declaração) confere com a mensagem de commit.
- **O2 — A base X não é o commit auditado na Pedra 64.** É o snapshot `zenodo-v64` recomposto (§1.6): conteúdo idêntico ao auditado salvo o comentário da l. 435 do módulo III, já corrigido exatamente como a minha errata 64-C1 recomendou. Fato de continuidade registrado; a auditoria da 64 carrega para X.
- **O3 — Sem código e sem standard Borel, resta o critério.** Os teoremas fortes de existência (`muInf`, `existsUnique_measure`) pedem `[StandardBorelSpace G]` (ou um `Code` explícito); sem isso, o módulo II entrega só `Cover ↔ ∃` limite projetivo — e o cabeçalho declara que nenhuma impossibilidade é afirmada nesse caso. Delimitação honesta; o caso do modelo de sinais e os grupos borelianos padrão estão cobertos.
- **O4 — Redação.** O cabeçalho do módulo IV diz que as leis de um elo só não determinam a extensão — frase editorial correta e importante (a unicidade é sobre **todas** as janelas); registro para que não seja lida como fraqueza do teorema.

## 12. Limitações, veredito e encerramento

**Limitações desta revisão.** (i) **Sem execução Lean nesta revisão**: nenhuma verificação de tipos, defeq ou kernel foi executada; toda a conferência é leitura adversarial sobre os fontes e sobre a custódia. (ii) A assinatura SSH do commit está presente e **não autenticada** (sem chave do autor); a identidade do candidato foi fixada por hash Git e manifesto. (iii) Alegações de build (164 declarações — contagem conferida; conjunto de axiomas e ausência de `sorryAx` — não reproduzidas). (iv) A base X é um snapshot recomposto com história rasa em X; a continuidade com a Pedra 64 foi verificada por comparação de blobs (§1.6), não por cadeia de commits. (v) Interfaces Mathlib citadas como confiança de compilação (§2, O1).

**Veredito.** **PASS NO ESCOPO** para `C = 7beefe015f4cec81b0cb653385d5e12acacb77be` (pai único `X = 465911cca8bee600cb3a301a08a70068d2f22e0a`): nos sete eixos da fita, nenhum defeito encontrado; o desafio opcional foi construído e não toca a prova (§6.4); quatro observações sem impacto (§11). Os enunciados são consistentemente mais fracos que as leituras apressadas permitiriam — cada hipótese (regime, Cover, Code, standard Borel, localidade) está no lugar onde o contraexemplo correspondente a exigiria.

Original preservado byte a byte; nenhuma alteração, commit, push, PR, CI, tag, Release, depósito ou compartilhamento. Bytes e SHA-256 deste relatório são registrados fora do arquivo, na mensagem de entrega.

**HARD STOP.**
