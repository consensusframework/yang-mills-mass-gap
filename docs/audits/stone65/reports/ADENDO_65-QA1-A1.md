# ADENDO 65-QA1-A1 — Controle da substituição da lei conjunta pelo produto

**Data e fuso:** 2026-12-18, 11:57–12:10 UTC (08:57–09:10 em Florianópolis, UTC−3).
**Autor:** o mesmo auditor que assinou a 65-QA1 — bancada Lean executável; identificador de modelo configurado `claude-fable-5-2`; sessão `session_01KpRqfAYRvBbhSFLQNwVLmV`. Não cego (auditei as Pedras 60–65). Nenhum outro parecer foi consultado.
**Fita:** `00_FITA_65-QA1-A1.md` da raiz de `PEDRA65_PARA_QA1_A1.zip` (9.162.833 B, SHA-256 `af8bc62bd0989b7c0cc559379738be48a00bcd55ce0f111d61fc67ca78900a69`; CRC limpo, 8 nomes seguros e distintos; manifesto 7/7, cobertura exata, sem autoinclusão).
**Alvo congelado:** C = `7beefe015f4cec81b0cb653385d5e12acacb77be`, pai único X = `465911cca8bee600cb3a301a08a70068d2f22e0a`.
**Natureza:** adendo ao `RELATORIO_65-QA1.md` (19.703 B, `dd4aa07a…a92e`); não reabre a primeira passagem nem reescreve o parecer, as matrizes ou o `QA1_65_evidence.zip`. A fita histórica em `BASE_ORIGINAL` não foi executada.
**Modalidade:** execução Lean em cópias externas privadas, sobre a bancada de C já verificada e reconferida agora: HEAD = C, worktree limpo, sem remoto, Lean 4.15.0, manifesto `c376bbe9…1227`, 9/9 revisões, 140 `.olean` do **meu** rebuild limpo de 17/12 (os cinco novos com os hashes registrados naquele dia). O rebuild integral **não** foi repetido.

## Resultado

**Mantenho o veredito sobre C: PASS NO ESCOPO**, global e por eixo. Nenhuma objeção de mérito a C surgiu. Os dois controles propostos fecham; a única falha foi de elaboração na proposta, reparada em cópia sem tocar os enunciados. Duas imprecisões editoriais de cabeçalho ficam confirmadas (§3), e cinco formulações do meu parecer ficam precisadas (§4).

## 1. Evidência original (reproduzido)

`QA1_65_evidence.zip` 79/79; os três avulsos idênticos às cópias internas e ao que entreguei; congelamento `fc350517…1d69` (23:15:44 UTC de 17/12) com os 45 hashes ainda válidos; prefixos pós-congelamento de `u3` e `u4` intactos. `ENSAIO/U8_A1.lean` (15.817 B, `6ae90e23…57a0`): os primeiros 13.017 bytes são o meu `u8_signs.lean` congelado; 2.800 B acrescentados.

## 2. Os dois controles (proposta de Can; execução minha)

| Tentativa | Fonte | Resultado |
|---|---|---|
| 1 | arquivo como entregue | rc 1; 2 erros, ambos num único `have` da prova de `A1_copied_both` (`measurable_pi_apply` dependente sem ascrição de tipo). `A1_marginal` e `A1_preserves_rectangle` já fecham. **Falha de elaboração**, não de formulação nem de C. |
| 2 | cópia nova, 2 linhas alteradas (ascrição de tipo dentro da prova) | rc 0, 0 erros, 0 avisos |

Os quatro enunciados não foram tocados; o diff está em `ensaio_attempt2/DIFF_vs_delivered.txt`. As saídas `sorryAx` da tentativa 1 são propagação do erro, não prova.

**Quatro tipos novos** (impressos por `#check`):
- `A1_marginal : ∀ (p : ZLink), Measure.map (fun U => U p) muCorr = signLaw`
- `A1_copied_both : ∀ (p q : ZLink), muCorr {U | U p = 1 ∧ U q = 1} = 2⁻¹`
- `A1_detect_product : lk 0 ≠ lk 3 ∧ muCorr {U | U (lk 0) = 1 ∧ U (lk 3) = 1} ≠ ((Measure.map (fun U => U (lk 0)) muCorr).prod (Measure.map (fun U => U (lk 3)) muCorr)) ({1} ×ˢ {1})`
- `A1_preserves_rectangle : Regime β χ → IsLocalEvent A {p} → IsLocalEvent B {q} → w μm β χ (A ∩ B) ≠ w μm β χ A * w μm β χ B → (ν μm hR ({p} ∪ {q})) (base ({p} ∪ {q}) (A ∩ B)) ≠ (ν μm hR {p}) (base {p} A) * (ν μm hR {q}) (base {q} B)` (para todo `G` de grupo mensurável, `μm` probabilidade σ-finita)

**Quatro certidões novas**, todas `[propext, Classical.choice, Quot.sound]`. São separadas do prefixo de **38** inspeções de U8 — que se repetem com mesmo nome, lista e ordem; o log original é prefixo exato do novo — e do conjunto de **164** do projeto, que não foi tocado. No apêndice: nenhum `sorry`, `axiom`, `native_decide`, `set_option` ou supressão de lint.

**O que o controle A detecta.** Numa lei de referência **artificial** — `muCorr`, um sinal uniforme copiado em todos os elos, que **não** é uma solução da 65 nem a lei do modelo — as projeções em dois elos distintos são ambas `signLaw`, e o evento "ambos +1" tem massa 1/2, diferente da massa que o **produto real** das duas marginais (`Measure.prod`) dá ao retângulo `{1} ×ˢ {1}` (1/4). Ou seja: com dados de referência que não se fatoram, a comparação com `Measure.prod` acusa a troca da lei conjunta pelo produto. Isso corrige a direção do meu U8 original, que só rejeitava `muCorr` contra a lei de β = 0.

**O que o controle B obriga.** Na API de C, a marginal na janela `{p} ∪ {q}` dá à interseção de dois eventos de um elo exatamente o peso prescrito `w (A ∩ B)` (`ν_base`). Logo, **se** os pesos prescritos não se fatoram nesse retângulo, a marginal do candidato também não: C não pode ter trocado a lei conjunta pelo produto ali. A conclusão é **condicional**. A hipótese `hne` não foi instanciada por ninguém; `muCorr` não foi identificada com `ν`; não há testemunha de interação. O lado direito é um produto de números, não um `Measure.prod`.

**O que continua aberto.** Se, no regime com β > 0, existe um par de eventos de um elo cujos pesos prescritos não se fatoram; a forma das leis de um elo com interação (nada foi deduzido sobre serem uniformes); e qualquer resultado novo para β positivo. Nenhum deles foi pedido nem tentado.

**Complemento meu na mesma cópia** (`complement_QA1/U8_A1_QA1.lean`; escrito e executado por mim; 1 execução, rc 0, 0 avisos; 13 certidões a mais, todas em subconjuntos do trio):
- `A1q_onelink_all`: para **todo** elo `p`, `muCorr {U | U p = 1}` é o valor prescrito pela lei local em β = 0 (1/2).
- `A1q_lk_injective`: a sequência `lk` **deste arquivo** é injetiva.

## 3. Cabeçalhos de C (lidos nos fontes rastreados; C não foi editado)

- **D-4 — `LocalMeasureExtension.lean`, linhas 31–33:** "`Cover` is not assumed anywhere in this module". Literalmente não confere: **cinco** teoremas do módulo recebem `hC : Cover μm β χ` como hipótese explícita (`one_le_mstar_univ`, `lam_univ`, `lam_isProbabilityMeasure`, `lam_loc`, `isProjectiveLimit_lam`). O que é verdadeiro é "não assumida globalmente": não é axioma, variável de seção nem instância, e onde entra está nomeada no enunciado. "Não assumida globalmente" **não** é igual a "not assumed anywhere". Imprecisão editorial.
- **D-5 — `LocalCoverCompactness.lean`, linhas 25–26 e 202–204:** "a standard Borel space has a code". Falso para o espaço vazio: `Empty` é boreliano padrão na Mathlib (instância encontrada) e não tem código, porque o decodificador `r : Bits → G` é total (`empty_standardBorel_no_code`, meu, executado). O **enunciado** está certo — `exists_code` recebe `g₀ : G` —; o cabeçalho e a docstring omitem a condição de não vazio. Imprecisão editorial.
- **Provas não afetadas:** um grupo tem `1`, e `cover_of_standardBorel` usa `exists_code (1 : G)`; um código, por sua vez, força `G` não vazio (`nonempty_of_code`).

## 4. Precisões ao meu próprio parecer (o original fica como está)

- **A-2 (retirada da necessidade).** Escrevi que um teste separando a lei verdadeira do produto em β > 0 "exigiria `ω(fZ) ≠ 0`". Isso era **uma** rota suficiente (o evento de quatro elos da plaqueta), não condição necessária para qualquer teste: os controles A e B usam retângulos de dois elos. Aceito a correção.
- **Eixo 1, "em β = 0 a lei verdadeira é o produto".** É uma **declaração minha**, matematicamente padrão, que **não** provei em Lean nesta auditoria. Não é fato reproduzido.
- **U8, "tem a lei certa de um elo".** Na primeira passagem só estava provado o evento `Eone` no elo `a0` (`U8_onelink_agree`). O enunciado universal sobre as projeções de `muCorr` em qualquer elo é `A1_marginal` (proposta de Can), e a concordância com o valor prescrito em todo elo é `A1q_onelink_all` (meu) — ambos deste adendo.
- **U9 e `lk`.** `u9` prova a injetividade de uma definição **textualmente repetida** de `lk`, num arquivo compilado em separado; a constante de `u8` é outra. Em `u8` só estavam provados a injetividade da cauda e que os quatro primeiros elos cobrem `sqZ 0`. "Sequência injetiva" no desafio apoiava-se na identidade de texto; o vínculo em Lean passa a existir com `A1q_lk_injective`.
- **Totais dos testes.** 136 teoremas, 27 definições e 159 certidões são **somas de saídas por arquivo**. Os nomes não são globalmente distintos: há 156 nomes curtos distintos, e 7 se repetem em dois arquivos (`fillc`, `measurable_fillc`, `single_not_local`, `ell`, `ell_inj`, `hR0`, `lk`).
- **U3, limite do rastreador.** `collectLG` segue recursivamente só constantes `LatticeGauge.*`; `allUsed` coleta as referências **imediatas** (tipo e valor) dos termos alcançados. Não é varredura da Mathlib: "não alcança X" queria dizer "nenhuma constante do projeto alcançada menciona X". Complemento executado agora (`complement_QA1/a1_precisions.lean`): fecho **completo**, Mathlib e núcleo incluídos, de `cover_of_code` — 34.549 constantes, 1.494 do projeto — **não contém** `StandardBorelSpace`, `IsProjectiveLimit`, `lam`, `mstar`, `muInf`, `HasLocalLaw` nem `exists_code`. Contém `PolishSpace`, que não é hipótese sobre `G` no tipo de `cover_of_code`. Limite que permanece: o fecho segue `type` e `value?`; constantes sem valor não são abertas.
- **U3, "insumos de volume finito".** Impreciso. `ν` usa o `P` da 64, que é `ω`, um **valor-limite** nos volumes (o fecho de `ν` contém `ω`, `P` e `limUnder`). O correto é: insumos de **janelas finitas** — leis marginais em janelas finitas, feitas de valores-limite —, cuja construção dispensa medida global (o fecho de `ν` não contém `lam` nem `IsProjectiveLimit`). "Janela finita" não é "volume finito".
- **Hipótese boreliana na rota do código.** Com `Code G` explícito (`cover_of_code`, `hasLocalLaw_lam_of_code`, `existsUnique_of_code`) ela não entra: o fecho completo de `existsUnique_of_code` não contém `StandardBorelSpace`. Ela entra só para **produzir** o código (`exists_code`). Quanto a `muInf`: a **assinatura** não a carrega (é `lam` para todo `G`; fecho sem `StandardBorelSpace`, `Cover` ou `exists_code`); a **normalização** sim — `muInf_isProbabilityMeasure` e `hasLocalLaw_muInf` a exigem, via `cover_of_standardBorel` → `exists_code` + `cover_of_code`.

## 5. Autoria e execução

| Item | Proposto por | Executado por |
|---|---|---|
| Parecer 65-QA1, `u0`–`u9`, congelamento | QA1 (original) | QA1, 17/12 |
| `A1_marginal`, `A1_copied_both`, `A1_detect_product`, `A1_preserves_rectangle` | Can / coordenação, sem execução prévia | QA1 (este adendo) |
| Reparo de elaboração da tentativa 2 (2 linhas) | QA1 | QA1 |
| `U8_A1_QA1.lean` (complemento) e `a1_precisions.lean` | QA1 | QA1 (o segundo em 2 execuções: errei o tipo de um contador; tentativa preservada) |
| Leitura dos cabeçalhos | coordenação | QA1, nos fontes de C |

## 6. Limitações

Rebuild integral não repetido (bancada de C reconferida por HEAD, manifesto, revisões e hashes dos `.olean`). Assinatura do commit segue não autenticada. Os controles valem para o modelo de dois sinais em β = 0 (A) e condicionalmente para todo `G` (B); nenhum trata β > 0. As 54 declarações "apenas lidas" da 65-QA1 continuam assim. Não tenho registro da versão do modelo além do identificador configurado acima.

## 7. Estado final

Worktree limpo em C; manifesto inalterado; originais preservados byte a byte. Nenhuma edição do candidato, commit, remoto, push, PR, CI, tag, Release, depósito ou comunicação com outro revisor; Pedra 66 não iniciada. **HARD STOP em C.** Retorno só para Ju.
