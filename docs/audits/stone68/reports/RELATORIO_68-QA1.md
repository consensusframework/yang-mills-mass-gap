# RELATÓRIO 68-QA1 — auditoria independente com bancada Lean · Pedra 68 · A memória do espelho

**Auditor:** Claude (QA1 independente, bancada executável) · **Sessão:** `session_01KpRqfAYRvBbhSFLQNwVLmV` · **Modelo configurado declarado pelo ambiente:** `claude-fable-5-2` (não tenho como verificar o modelo servido além dessa declaração) · **Data UTC:** 2026-12-27 · **Candidato:** C = `29824ba7a89556405d2552a4c08366db3eb4be35`, pai único S67 = `cd862831c98d5bbab8413d2bd6f0c389a2825700` · **Transporte:** `PEDRA68_PARA_QA1.zip`, 13.422.542 B, SHA-256 `836386faf77e1bd40ba2b80c7db88ec47e88cca456a5234656e7ee39b42a6b97`.

## Para a Ju, em palavras simples

Refiz tudo do zero, sem usar nada compilado pelo construtor: reconstruí o candidato a partir do pacote, compilei os 160 módulos, li os oito módulos novos inteiros e escrevi 111 testes meus (mais 15 exemplos), sendo 19 deles "controles negativos", isto é, tentativas de quebrar o que a Pedra afirma tirando uma hipótese de cada vez. Só depois de congelar isso abri a pasta do construtor.

O que a Pedra diz se sustenta: o espelho está na orientação certa, a regra do bloco atravessa o espelho exatamente sob as três simetrias declaradas, a "costura" é uma igualdade exata, a forma refletida é simétrica e não negativa na metade positiva, e o ganho de previsão do plano é a covariância refletida. Cada hipótese que testei é realmente necessária: sem ela, exibi um contraexemplo em Lean.

Encontrei uma única imprecisão, de redação num comentário (D-1), sem efeito sobre nenhum enunciado. Veredito global: **PASS NO ESCOPO**.

O desafio opcional tem resposta exata: os dois eventos são o **mesmo** conjunto, têm probabilidade 1/2, e portanto não são independentes (1/2 contra 1/4), embora B(F,F) = 0.

## Declarações de método

Esta auditoria **não é cega**. Auditei as Pedras 60 a 67 nesta mesma conversa; antes de escrever os testes li os oito módulos inteiros, incluindo os comentários (a fita pede), e a fita nomeia os eixos. A pasta `SEGUNDA_PASSAGEM` ficou fechada até o congelamento (só bytes e SHA-256 para o manifesto do transporte).

O ambiente de nuvem das auditorias anteriores foi substituído antes deste trabalho: bancadas, toolchain e dependências antigas não estavam mais em disco. Reinstalei elan e Lean 4.15.0 e deixei o Lake clonar de novo as nove dependências nas revisões do `lake-manifest.json` (sem `lake update`), baixando de novo a cache de build do Mathlib. Nenhum artefato do projeto ou de ensaio foi reaproveitado. Detalhes em `environment.txt`, `deps_fetch.log` e `deps_revisions.txt`.

Não editei o candidato, não fiz commit, push, PR, tag, Release, DOI nem acionei CI ou workflow. Não executei nenhum script histórico (`reconstruir.py`, `conferir68.py`, `espelho68.py`, `verificar_base.py`, ferramentas do construtor): foram apenas lidos. Não consultei o construtor nem outro revisor.

Linha do tempo (UTC, 2026-12-27): custódia 10:09; dependências 10:10–10:12; build limpo 10:12:09–10:34:02; congelamento da primeira passagem **10:54:23**; abertura da segunda passagem **10:54:30**; conferência final 11:03.

## 0. Custódia, reconstrução e rebuild

**Transporte.** 23 entradas, CRC limpo, sem caminhos inseguros nem links; manifesto 22/22 com cobertura exata, sem autoinclusão (`custody_package.txt`).

**Reconstrução isolada, sem remoto** (`git_reconstruction.txt`). Pack da base indexado, bundle verificado e desempacotado; C tem pai único S67; árvores de S67 `ca06d776…` (Phase3 `60b0748f…`, LatticeGauge `d59c9c9e…`) e de C `18428b96…` (Phase3 `3ef3fdd8…`, LatticeGauge `714341d7…`); nove caminhos, oito adições em modo 100644 e `lakefile.toml` com uma linha trocada; diff binário de 146.337 B **idêntico byte a byte** ao distribuído; os 152 módulos anteriores com blobs idênticos; 400 → 408 arquivos; `FONTES` igual ao checkout (9/9); `fsck` limpo. No lakefile, os 152 globs anteriores são prefixo e os oito novos vêm ao fim, na ordem, sem duplicata. Assinatura presente no commit, **não autenticada**.

**Rebuild próprio** (`build_full_clean.log`, `build_counts.txt`). `lake build` em Phase3 sem `.lake/build` prévio: exit 0, 1.313 s, **160 Built distintos, 0 Replayed, 0 erros, 0 `sorryAx`**. As nove dependências estão nas revisões do manifesto, limpas; manifesto, toolchain e lakefile iguais antes e depois.

| Conferência | Resultado |
|---|---|
| Certidões de axiomas | 1.784 = 1.509 herdadas + 275 novas, cada nome uma vez |
| Herdadas contra a referência | nomes, axiomas, módulo, linha e ordem por módulo idênticos ao meu log da 67 |
| Novas por módulo | 75 / 18 / 43 / 24 / 20 / 11 / 69 / 15, na ordem das declarações, emitidas pelo módulo que declara |
| Conjuntos de axiomas das 275 | 229 trio, 29 {propext, Quot.sound}, 16 {propext}, 1 vazia (`σ`) |
| Blocos de aviso | 114 = 114 (multiconjunto de blocos completos); 0 nos oito módulos; 0 de dependências |
| Censo (convenção do README) | 160 módulos / 55.205 LF / 3.297 linhas de regex / 1.784 comandos |

A referência da 67 foi autenticada dentro de S67: `docs/audits/stone67/packages/QA1_67_evidence.zip`, SHA-256 `df6c43fd…8d6c`, manifesto interno 113/113, log `d48d3ae9…9494` (`baseline_authentication.txt`).

**Higiene dos oito módulos** (código, sem comentários; `census_positions_hygiene.txt`). Nenhum `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `opaque`, `set_option`, `attribute`, macro ou `elab`. Três `scoped instance`. Os `omit … in` só retiram argumentos de instância não usados. 21 `decide` de núcleo em `WilsonSignPhotograph` (fatos finitos). Nenhum `example` anônimo. Imports: cadeia Geometry → Transport → Photograph → Seam → Gain → Zero, com `WilsonSignPhotograph` e `WilsonUnitaryReflection` sobre `WilsonReflectionZero` (a última também sobre `HaarUnitary`); a primeira importa `WilsonSpatialCovariance` e `GaugeInvariance`.

## 1. Os oito eixos (primeira passagem)

Testes próprios em nove arquivos fora da árvore, no namespace `…S68.QA68`: **111 resultados nomeados** (106 teoremas, 5 definições) e **15 exemplos anônimos**, todos fechados, 0 erros e 0 avisos na rodada final; 19 controles negativos. Cada nomeado tem `#print axioms` e `#check @` individuais; conjuntos: 105 trio, 3 {propext, Quot.sound}, 3 {propext}. Um rastreador próprio registra, para cada resultado meu, quais declarações da Pedra entram no termo de prova. Tentativas preservadas em `tests/attempts/` (cinco rodadas de correção; todas as falhas foram deslizes meus de elaboração, nenhuma refutação).

### Eixo 1 — Plano e orientação: PASS NO ESCOPO

- Calculei ρ, a altura z e θ em t = −1, 0, 1: o elo temporal em t = 0 vai ao de t = −1 e vice-versa; os espaciais em t = 0 ficam fixos; θ inverte os temporais.
- Reprovei z(ρℓ) = −z(ℓ) direto das definições.
- A palavra temporal refletida é o **conjugado do inverso** (identidade própria `W1_word_time_conj`) e **não** o inverso literal: testemunha em S₃, no nível do grupo e no de uma configuração concreta.
- `Adm` é necessária em `faceLinks_ρP`: para uma face não admissível a igualdade falha (`W1_adm_needed`).
- Uma face não cruza os dois lados estritos (`W1_no_cross`) e pode tocar o plano e um lado (`W1_touch`).
- Fora do plano, Θ move a leitura (`W1_Theta_moves`); θ não é o transporte ingênuo U∘ρ.

### Eixo 2 — Transporte da lei: PASS NO ESCOPO

- Rederivei `KΛ (ρ∘b) (Θf) U = KΛ b f (θU)` a partir das peças: J, `updF`, lei produto, peso, numerador e normalizador (`W2_KΛ_reflect_own`).
- As duas hipóteses sobre χ são **conjuntamente necessárias** para a energia refletida da face temporal: da identidade saem a função de classe e a invariância por inversão (`W2_char_hyps_necessary`).
- `Regime` não fornece nenhuma delas: exibi χ no regime que não é de classe nem simétrico (`W2_regime_no_symmetry`).
- Para um elo temporal, o transporte de P é exatamente ∫φ(u⁻¹) = ∫φ(u) (`W2_reflect_iff_inv`), e falha para uma massa pontual em a ≠ a⁻¹ (`W2_inv_needed`).
- Bloco vazio: o núcleo é a identidade sem hipótese alguma. Orientação mista calculada.
- O rastro confirma a separação: `θ_updF` usa só injetividade; `measurePreserving_J` só a invariância da medida; `KΛ_reflect` não alcança `Regime`.

Limite: o caso não injetivo não é decidível em teste, porque `updF` escolhe o índice por `Classical.choose`.

### Eixo 3 — Fotografia do plano: PASS NO ESCOPO

- Reprovei a estimativa contra `splice U` escrevendo os conjuntos ativos: cada elo de `inside r s` ou é sorteado **nas duas cópias** (altura positiva) ou não é sorteado em nenhuma e coincide em U e `splice U` (altura ≤ 0). Vale para todo s.
- Reprovei a cota do previsor: `Pos s` entra só na troca de `splice` por `planeOnly`, onde a localidade do núcleo alcança apenas elos não negativos.
- Os dois lados aproximam o **mesmo** `hr r s f` (`W3_Km_own`).
- ε = 2C|s|q^r paga o suporte original. Extremos: r = 0 dá 2C|s|; C = 0, s = ∅ e β = 0 com r ≥ 1 dão zero; na ponta β = 1/40000, ε ≤ 2C|s|(27/5000)^r.
- `Pos s` é necessária: para a leitura de um elo de altura negativa, no modelo dos sinais em β = 0, a cota falha (`W3_pos_needed`).

### Eixo 4 — Costura: PASS NO ESCOPO

- Refiz `B(f,g) = E[(K₊f)(K₋Θg)]` com as duas retiradas **na outra ordem**: primeiro o bloco refletido de g, depois o bloco positivo de f, sendo o fator exterior já a média `Km(Θg)`. Para isso provei um lema próprio: o suporte de energia de um bloco refletido não tem elo positivo.
- Nenhuma simetria chega a `B_eq_KK` (rastro: não alcança `KΛ_reflect`, `measurePreserving_J` nem `reflected_char`). As simetrias entram só no limite.
- Não há independência escondida: a forma não fatora (B(X,X) = 1 contra E[X]·E[ΘX] = 0).
- Diagonal não negativa reobtida com o limite feito à mão.
- A igualdade das médias, lida num elo temporal, compara o **inverso** do elo em t = −1 com o elo em t = 0 (`W4_mean_link`).
- Entradas cruzadas podem ser negativas (B(X,−X) = −1). Fora da metade positiva a positividade **falha**: B(Y−Z, Y−Z) = −2 (`W4_pos_needed`).

### Eixo 5 — Ganho: PASS NO ESCOPO

- Reobtive `Risk(h) − L = B(f−h, f−h)` por bilinearidade, rota diferente da do módulo.
- `B_residual_eq` usa o bloco original de f; a cota traz |s| e não o suporte ampliado do resíduo. Apliquei-a: em β = 0, r ≥ 1, o resíduo tem forma nula.
- O ínfimo em ℝ não é valor espúrio: o conjunto de riscos é não vazio e limitado inferiormente por 0 sem hipótese alguma; as constantes são previsores do plano, logo inf ≤ variância.
- Ínfimo não é mínimo em geral, e o módulo não afirma mínimo. Em β = 0 ele é atingido (`W5_beta0_attained`).
- Previsão por zero e pela média diferem pelo quadrado da média.
- Nenhuma esperança condicional nem projeção ortogonal no fecho de `sInf_riskSet` (rastro).

### Eixo 6 — Nulidade: PASS NO ESCOPO

- Reprovei o caso degenerado de Cauchy–Schwarz com um ponto explícito da parábola, sem discriminante e sem dividir por B(g,g).
- Apliquei a equivalência com as leituras do plano nos dois sentidos: F é ortogonal a X; H não é ortogonal ao plano. A volta não usa minimizador (usa a sequência `hr`).
- `cov_le` vale sem `Pos` e sem as simetrias: apliquei-a a Z, que vive em t = −1 (`W6_cov_le_no_pos`). `cov_two_sided` exige-as só pela cota inferior.
- A separação é em camadas de incidência (`inside r s`) e é necessária: para X, no plano, a covariância é 1 e a cota seria 0 (`W6_sep_needed`). Um elo do plano viola a separação para todo r ≥ 1.
- Fator e sinal: 2C²|s|q^r, com 0 ≤ Cov do lado esquerdo.

### Eixo 7 — Sinais: PASS NO ESCOPO

- `μ0` é a medida da Pedra 65 em β = 0, por `rfl`.
- Reexecutei o cancelamento de um elo a partir da base e apliquei-o por **outro** elo da face: E[F] = 0 e B(F,F) = 0 não dependem do elo escolhido.
- F não é a função nula (F(1) = 2) nem nula quase sempre (E[F²] = 2).
- F e ΘF são não correlacionadas e **não independentes**: E[F²(ΘF)²] = 8 contra 2·2 = 4.
- L(F) = 2, atingido pelo previsor zero; L(H) = 0, atingido por X.
- Todos os momentos saem da lei local e de identidades ponto a ponto; nenhuma enumeração substitui a medida.

### Eixo 8 — U(n): PASS NO ESCOPO, com uma imprecisão de redação

- As três instâncias são `scoped`: fora do namespace não são sintetizadas (`fail_if_success`), dentro são. A rota Polonês → Borel padrão funciona para `UG 2`.
- Tipos instanciados de fato: leitura de plaqueta em U(2) com β genérico e em U(1) na ponta β = 1/40000; `μU` é `muInf (haarU n)` por `rfl`.
- A igualdade das médias em U(2) compara a plaqueta em t = −1 com a de t = 1.
- Não encontrei extrapolação para SU(n), reconstrução completa, evolução, lacuna ou contínuo: os textos as negam expressamente.

**D-1 (imprecisão de redação; comentário).** O cabeçalho de `WilsonUnitaryReflection.lean` (linhas 29–30) diz que `[NeZero n]` "is required by `uChar`'s definition". O tipo impresso é `uChar : (n : ℕ) → ↥(Matrix.unitaryGroup (Fin n) ℂ) → ℝ`, sem esse argumento. `NeZero` é exigido pelos fatos da base sobre o caráter (`uChar_one`, `measurable_uChar`, `abs_uChar_le_one`, `uChar_isClassFunction`), por `haarU` e pelas instâncias. Em n = 0, `uChar 0 1 = 0`. Nenhum enunciado é afetado.

### Desafio opcional

Com E = {F = 0} e E′ = {ΘF = 0}:

- **E = E′ como conjuntos** (ponto a ponto), e ambos são o evento do plano {X = −1} (`W9_events_equal`, `W9_plane_event`).
- E é mensurável (pré-imagem de {0} por F mensurável).
- **μ0(E) = 1/2** exatamente, em `ENNReal` e em valor real.
- **μ0(E ∩ E′) = 1/2 ≠ 1/4 = μ0(E)·μ0(E′)**: não são independentes.

Escopo para a leitura do espelho: B(F,F) = 0 diz que F e sua imagem são não correlacionadas, não que as duas metades sejam independentes. O evento {F = 0} é ele mesmo um evento do plano, visto igualmente dos dois lados. Vale no modelo dos sinais em β = 0; nada se conclui para β > 0 ou outros grupos.

## 2. Segunda passagem

Aberta às 10:54:30Z, depois do congelamento (`first_pass_freeze.txt`, 121 entradas, SHA-256 `698ff6fc…29a9`).

**Custódia** (`second_pass_custody.txt`). Seis itens 6/6 contra o manifesto do transporte. Manifestos reproduzidos: L 96/96, transporte L 6/6, A 181/181 e 99/99, transporte A 15/15 e 3/3. Avulsos idênticos às cópias internas. Bundle e diff de `GIT` conferem com `06_candidato/deliverables_sha256.txt`; os nove blobs conferem.

**Promoção nome a nome** (`second_pass_promotion.txt`, leitores próprios).

- Fontes promovidas na evidência L idênticas ao checkout (8/8 e lakefile).
- Corpos A → C fora do cabeçalho: 13 trechos diferentes, a saber 7 imports, 3 `instance` → `scoped instance`, e 3 em Unitary (docstring da seção reescrita, quatro `example` removidos). Bloco final de C: só os `#print axioms`.
- Os 275 tipos impressos pelo integrador limpo da A coincidem com meus `#check @`.
- `MATRIZ_A_L.tsv`: 275 linhas, mesmos nomes e ordem; módulo, linha de declaração e linha de inspeção iguais às minhas; axiomas iguais aos do meu build.
- B3/B4: a única diferença de fonte é `+omit [Fintype ι] in`; oito declarações descem uma linha; `LINHAS_B4.tsv` confere com minha leitura das duas fontes.

**Os cinco grupos do adendo** (`second_pass_addendum.txt`). Conferidos: um único tipo difere entre os dois integradores (`Jequiv_apply`, sem `[Fintype ι]`); 351 = 275 + 76 e os tipos de declaração; 33 tentativas, 17 com rc = 0; log da bancada com 152 Built, 1.332 replays de dependências, 114 + 4.599 avisos; hipóteses do grupo 5 coincidem com meus rastros. O construtor distingue evidência contemporânea de observação posterior: `cache_heads_observed.txt`, `bench_400_files_observed.tsv` e `clean_run1` são anexos posteriores com procedência declarada.

**Logs do construtor com meus leitores** (`second_pass_builder_logs.txt`). Build dirigido: 129 Built (8 novos), 275 listas novas iguais às minhas. Rebuild integral: 160/0, 114 blocos, 1.784 certidões com nomes, axiomas e posições iguais ao **meu** build. A diferença é só de ambiente: lá 1.332 replays de dependências, aqui nenhum.

**Controles reproduzidos com meus oleans de C** (`second_pass_controls.txt`, `controls_rerun/`), fontes sem alteração:

| Controle | rc | Resultado |
|---|---|---|
| `T68L_Tests` | 0 | log vazio, idêntico ao do construtor |
| `T68L_Pontes` | 0 | 10.111 B, idêntico byte a byte; P1–P10 no trio; quatro exemplos elaboram |
| `T68L_Sonda` | 0 | 190.106 B, idêntico byte a byte ao do construtor **e** ao integrador limpo da A; 351 nomes, tipos e listas |

Leitura das pontes, à mão, nos tipos impressos pela minha rodada:

- **P1**: raios r e k independentes, ambos universais; nenhuma simetria no tipo.
- **P2–P4**: suporte vazio (igualdade), C = 0 (igualdade), β = 1/40000 (cota com (27/5000)^r).
- **P5**: `(B(f,g) − B(hr f, g))² ≤ ε²·B(g,g)`; o fator é ε² e não se divide por B(g,g).
- **P6**: nulidade estável por fator do plano.
- **P7**: B(F²,F²) = 8 é o valor **bruto**; o controle do candidato, 4, é o **centrado** (8 − 2·2). Coincide com meu `W7_mixed_fourth`.
- **P8**: |F| = 1 + X e |ΘF| = |F| ponto a ponto, compatível com o desafio.
- **P9**: ínfimos 2 e 0, iguais aos meus L(F) e L(H).
- **P10**: especialização de P4 a `μU n` na ponta, para todo n com `NeZero`.

As pontes e os 76 testes são controles externos: **não os atribuo a C**.

**Diferenças entre entrega e fita.** Nenhuma nos números pedidos. Registro: os controles do construtor foram compilados às 20:54Z sobre a árvore preparada, antes do commit das 21:19Z (o `env.txt` deles mostra HEAD = S67). Minha rodada sobre os oleans de C dá saída idêntica, o que fecha essa distância.

A segunda passagem não alterou nenhuma conclusão da primeira.

## 3. Matrizes

**Declarações** (`68_QA1_DECLARATION_MATRIX.tsv`, 275 linhas de dados): nome completo, tipo (meu `#check @`), módulo, linha da declaração e linha da inspeção em colunas separadas, espécie, axiomas, modalidade e referência. Uma modalidade por nome, critérios no cabeçalho de `make_decl_matrix.py`:

| Modalidade | Total | Teoremas | Definições e instâncias |
|---|---:|---:|---:|
| rederivada | 26 | 26 | 0 |
| aplicada | 117 | 88 | 29 |
| só no tipo | 10 | 1 | 9 |
| lida | 122 | 121 | 1 |

"Lida" quer dizer: fonte lida por inteiro, tipo e axiomas impressos por mim, sem uso direto num teste meu. Três das "rederivadas" seguem a mesma rota do candidato e estão marcadas como reexecução (`measurePreserving_J`, `Foto.integral_mul_R_eq_zero`, `Unitary.uChar_inv`).

**Errata própria.** Depois do congelamento reclassifiquei três definições de "aplicada" para "só no tipo" (`Plane`, `θ`, `Foto.H`): nenhuma prova minha as desdobra; são usadas por lemas do candidato. A matriz congelada ficou intocada; o delta e o motivo estão em `decl_matrix_final_delta.txt`.

**Testes** (`68_QA1_TEST_MATRIX.tsv`, 141 linhas de dados): 126 da primeira passagem (prefixo idêntico byte a byte ao arquivo congelado) e 15 da segunda, rotuladas como controles externos ou conferências.

## 4. Achados

| Id | Natureza | Onde | Efeito |
|---|---|---|---|
| D-1 | imprecisão de redação | comentário de `WilsonUnitaryReflection.lean`, l. 29–30 | nenhum enunciado afetado |

Observações, que não são defeitos:

- **O-1.** O README em C é idêntico ao de S67 e ainda traz os números da 67. O censo acima segue a convenção dele sobre a árvore de C. Assunto de publicação, fora do escopo de C.
- **O-2.** `Adm` não é matematicamente necessária para as cotas de altura (os quatro elos de uma face não dependem da ordem das duas direções); é necessária em `faceLinks_ρP`.
- **O-3.** O adendo lista cinco casos T5 nomeados; a fonte dos testes tem também `T5_A_zero`. Detalhe de contagem num texto do construtor.

## 5. Veredito

| Eixo | Veredito |
|---|---|
| Custódia, reconstrução, rebuild | PASS NO ESCOPO |
| 1 Plano e orientação | PASS NO ESCOPO |
| 2 Transporte da lei | PASS NO ESCOPO |
| 3 Fotografia do plano | PASS NO ESCOPO |
| 4 Costura | PASS NO ESCOPO |
| 5 Ganho | PASS NO ESCOPO |
| 6 Nulidade | PASS NO ESCOPO |
| 7 Sinais | PASS NO ESCOPO |
| 8 U(n) | PASS NO ESCOPO (D-1, redação) |
| Segunda passagem | consistente com a primeira |
| **Global** | **PASS NO ESCOPO** |

- **Falha de mérito:** nenhuma.
- **Imprecisão de redação:** D-1.
- **Escopo.** O que está provado é positividade refletida **semidefinida**, na diagonal, para leituras locais limitadas da metade fechada positiva, no regime 0 ≤ β ≤ 1/40000, com as três simetrias como hipóteses explícitas. Isso não é dinâmica, matriz de transferência, lacuna espectral nem limite do contínuo, e não é uma reconstrução de Osterwalder–Schrader. U(n) não é SU(n). A fotografia é em β = 0 e sinais.
- **Limites desta auditoria.** 122 declarações foram apenas lidas e tipadas. Os controles em Python não foram executados. O caso não injetivo de `updF` não é testável. A assinatura do commit não foi autenticada. O remoto não foi consultado (os registros remotos do construtor foram só lidos). A cache do Mathlib veio da rede. Não verifico a identidade do modelo além do que o ambiente declara.

**HARD STOP em C.** Nada foi alterado, publicado ou repassado. Devolvo só à Ju.
