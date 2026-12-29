# ADENDO 69-QA1-A1 — precisões e controle algébrico externo

**Papel:** auditor Lean (QA1), a mesma instância que emitiu o relatório 69-QA1 · **Modelo configurado declarado pelo ambiente:** `claude-fable-5-2` (não verifico além dessa declaração) · **Data UTC:** 2026-12-29 · **Alvo congelado:** C = `92e6896fce34c1d45504a5b7063643cde86ed297`, pai único S68 = `6b0fe0d833393aba69009f98ba1442b71952d77c`.

Este adendo não substitui nem edita o relatório, as matrizes, os testes ou a evidência da 69-QA1. Onde digo "redação substitutiva", o texto vale como errata lida ao lado do original.

Referências: `E/` é o conteúdo de `QA1_69_evidence.zip` da 69-QA1; `A1/` é o conteúdo de `QA1_69_A1_evidence.zip` deste adendo; "relatório" é `RELATORIO_69-QA1.md`.

## Resumo

**Veredito mantido: PASS NO ESCOPO**, global e nos oito eixos. Nenhum ponto da fita atinge um enunciado de C.

Aceito todos os pontos de §1 e §2. São imprecisões minhas de relato, não do candidato: seis frases do relatório ficam com redação substitutiva, e dois números de um arquivo de controle estavam errados por um.

A sonda algébrica da coordenação compila **como está**, só com Mathlib: rc 0, sem erro nem aviso, quatro tipos impressos, quatro listas com o trio de axiomas.

A cadeia pedida em §3 existe e está localizada: `W9_main` alcança `S67.q_lt_one` pela **definição** de `TnQ`, que guarda dentro de si a prova de que o passo preserva o espaço nulo.

**Um aviso de custódia:** a mensagem que trouxe este pacote não informou SHA-256 externo. Calculei `f7c4ab801265049edc06333d3e626f0b5faeafb6effdd8c51f73654a7a8addfa` (15.060.433 B); peço que você compare com o seu. Segui porque o manifesto interno e os quatro originais conferem.

## Custódia

Registro em `A1/custody_A1.txt`.

- Transporte: 8 entradas, nomes seguros e únicos, sem links, CRC limpo.
- Manifesto da raiz: 7/7, cobre tudo salvo ele próprio.
- `ORIGINAIS/`: os quatro avulsos são idênticos byte a byte aos que entreguei. Na extração nova do ZIP de evidências, manifesto 157/157, as três cópias internas idênticas e 130/130 do primeiro congelamento (`first_pass_freeze.txt`, SHA-256 `2c9cb503…c218`).
- `REFERENCIA/`: mesmo transporte da 69-QA1 (`76291475…7466`), idêntico ao da minha bancada. Não o extraí aqui nem executei nada aninhado; o 18/18 dele foi conferido na 69-QA1.
- Candidato ao fim: HEAD = C, estado limpo, sem remoto.

## 1. Unidades e alcance

### 1.1 Eixo 4 — d = 0 e a₀ = 0: aceito

O relatório (linha 94) juntou dois testes de alcance diferente.

| Teste | Onde | Tipo provado |
|---|---|---|
| `W4_d_zero` | `E/tests/w4_scalar.lean` 70–74; matriz de testes, linha 51 | com dominação por M·0ⁿ: **a 1 = 0**, e nada mais |
| `W4_a0_zero` | idem 76–80; matriz, linha 52 | com a 0 = 0 e 0 ≤ d: **a n = 0 para todo n** |

O comentário que a matriz reproduz para `W4_d_zero` ("the sequence vanishes from the first step on") também promete mais do que o tipo.

**Redação substitutiva.** "Com d = 0, `W4_d_zero` prova a 1 = 0. Para n ≥ 1 a anulação segue direto das hipóteses (0 ≤ a n ≤ M·0ⁿ = 0), mas isso é consequência, não o tipo provado; o índice 0 fica livre. Com a 0 = 0, `W4_a0_zero` prova a n = 0 para todo n."

O exemplo `zero_rate_example` da sonda da coordenação confirma o índice livre: a n = 0ⁿ satisfaz as três hipóteses com d = 0 e tem a 0 = 1 (compilado; §3).

### 1.2 Eixo 5 — "positiva", majorante e autovetor: aceito nos três

**`W5_pow_own`** (`E/tests/w5_contraction.lean` 97–111; matriz, linha 63). No comentário "again centred, positive and local", *positive* é a condição `Pos` sobre o **suporte**: é o que a linha 107 usa, `pos_shift hs n`. Não é sinal dos valores; uma função centrada não nula toma valores dos dois sinais.

**Redação substitutiva** (relatório, linha 102, e leitura do comentário da matriz). "…a leitura transladada, que continua centrada, local e com suporte na região positiva (`Pos`)."

**`W7_edge_factor`** (`E/tests/w7_projection.lean` 119–122; matriz, linha 93). O tipo é S67.q β² ≤ (27/5000)² para 0 ≤ β ≤ 1/40000. É um **majorante uniforme**. Não prova que 27/5000 seja atingido nem que a taxa seja ótima. O rótulo "the largest factor in the regime" excede o tipo.

**Redação substitutiva** (linha 122). "No regime, (q β)² é majorado por (27/5000)²; não testei se o majorante é atingido."

**`W8_eigen_bound`** (`E/tests/w8_rigidity.lean` 111–120; matriz, linha 97). Hipóteses: uma classe x **não nula**, de **média zero**, com TnQ 1 x = c • x para um c **real**. Conclusão: c² ≤ (q β)². É uma cota para um autovetor real centrado, se existir. Não afirma existência de autovetores nem diz nada sobre um espectro: não há completamento, operador limitado nem resolvente em C ou nos meus testes. O relatório não o citava no eixo 8; a precisão vale para a linha da matriz.

### 1.3 Eixo 7 / O-1 — topologia: aceito, com texto restrito

O que estava comprovado na 69-QA1 era pouco: `W7_topology_inferred` (`E/tests/w7_projection.lean` 116) fecha, e o log imprime o corpo como `inferInstance` (`E/tests/w7_projection.log` 19). Isso prova que **existe** uma instância naquele contexto, não qual. A cadeia que escrevi em O-1 era leitura minha, sem registro.

Registrei agora, em arquivo externo (`A1/src_ext/A1_topology.lean`, log `A1/ext/A1_topology.log`, rc 0):

| Busca | Instância impressa (linha do log) |
|---|---|
| `#synth TopologicalSpace ℍq` | `QuotientModule.Quotient.topologicalSpace ℕul` (1) |
| `#synth TopologicalSpace (V G)` | `instTopologicalSpaceSubtype` (2) |
| `#synth TopologicalSpace (Ω G → ℝ)` | `Pi.topologicalSpace` (3) |
| `#synth TopologicalSpace ℝ` | `UniformSpace.toTopologicalSpace` (4) |

Três igualdades por `rfl` ligam cada busca ao nome impresso, e o termo completo com `pp.explicit` está nas linhas 18–101 do log. As definições impressas do Mathlib são: topologia coinduzida pela projeção do quociente, sobre a induzida pela inclusão do subtipo, sobre a topologia produto.

**O que isso comprova.** A instância é do Mathlib; nenhuma declaração de C a constrói. No termo aparecem `V` e `Nul`, e não aparece `Bq`.

**O que não comprova.** `Nul` é definido pela forma B. Logo a topologia depende da forma **pelo subespaço que se quocienta**. Não provei que ela é igual, nem que é diferente, nem que é comparável à topologia que a diagonal de Bq definiria. Retiro "nada tem a ver com Bq".

**Redação substitutiva de O-1.** "Sob os imports do meu teste (Mathlib e `WilsonReflectedProjection`), a busca de instâncias encontra em `Hq` a topologia quociente do Mathlib: coinduzida, a partir da topologia produto de `Ω G → ℝ` restrita a `V`. Ela não é construída por C. Não comparei essa topologia com a de Bq."

**As três falhas** (`NormedAddCommGroup`, `Inner ℝ`, `MetricSpace`) estão em `A1/ext/A1_topology_fail.log`, com as três mensagens "failed to synthesize" (rc 1, esperado). São locais a esse contexto de imports e variáveis: dizem que a busca não encontra instância ali, não que a estrutura não possa existir. Não construí completamento.

### 1.4 Eixo 8 — o que a obstrução abstrata ilustra: aceito

`W8_abstract_obstruction` (`E/tests/w8_rigidity.lean` 148–159; matriz, linha 100) é um enunciado existencial sobre ℝ com a forma x·y. As propriedades **efetivamente** testadas do modelo T n x = (−1/2)ⁿ x são seis:

1. T 0 x = x;
2. T m (T n x) = T (m + n) x;
3. T n x · y = x · T n y;
4. T n x · T n x ≤ ((1/2)²)ⁿ · (x · x), para **todo** x;
5. 0 ≤ T 2 x · x;
6. T 1 1 · 1 < 0.

**O que fica de fora.** O fator é 1/2, um número fixo, e não q β; a contração vale para todo x, sem centragem; não há vetor Ω₀ fixo, média, projeção nem quociente; o espaço tem dimensão 1. Não é instância Wilson e não é modelo do conjunto de hipóteses e conclusões de C.

**Redação substitutiva** (linha 131 e comentário da matriz). "Essas seis propriedades, juntas, não implicam diagonal não negativa de um passo. Não se segue que o conjunto completo do que C prova deixe a questão em aberto, nem que a feche." A frase do meu comentário "the properties proved for the step do not by themselves give positivity" vale só para as seis.

Não ampliei o teste.

## 2. Rastreabilidade

### 2.1 Linhas dos cinco exemplos: aceito

A fita está certa quanto ao deslocamento. Os scripts cortam cada arquivo em `open MeasureTheory Finset`, que é a linha 59 de todo teste montado, e numeram o resto a partir de 1. O rótulo "source line" da matriz é, portanto, **relativo**: linha relativa r = linha r + 58 do `.lean` = linha r − 5 do `.body`.

| Matriz de testes (linha) | Arquivo | Escrito | `.lean` | `.body` |
|---:|---|---:|---:|---:|
| 80 | `w6_quotient` | 66 | 124 | 61 |
| 81 | `w6_quotient` | 67 | 125 | 62 |
| 89 | `w7_projection` | 46 | 104 | 41 |
| 90 | `w7_projection` | 49 | 107 | 44 |
| 91 | `w7_projection` | 52 | 110 | 47 |

Conferido lendo as linhas (`A1/example_line_map.txt`). Uma nota: a fita escreve "67/77" para o w6; os valores da matriz são 66 e 67.

**Alcance.** Os mesmos cinco números relativos aparecem em `E/decl_matrix_counts.txt`, no bloco "example uses found". **Não** chegam à matriz de declarações: a palavra "example" ocorre zero vezes nela, e as colunas de linha dela são linhas dos módulos de C. `Hq` está "aplicada" por uso listado à mão, não por exemplo.

Congelados não corrigidos.

### 2.2 Os 15 rederivados e os 14 testes de rederivação: confirmado

A diferença é exatamente `W7_polar`. As 15 referências da matriz de declarações apontam para 15 testes distintos; 14 têm natureza "rederivation" e o décimo quinto, `W7_polar`, está como "own extension", porque é a versão polarizada de `Bq_self_eq_sq_add`. Não sobra teste de rederivação sem declaração.

| Declaração de C | Teste | Natureza na matriz de testes |
|---|---|---|
| `map_T_eq` | `W1_map_T_own` | rederivation (reexecução) |
| `integral_Tn` | `W1_mean_own` | rederivation |
| `B_Tn_left` | `W2_B_left_own` | rederivation |
| `B_Tn_Tn` | `W2_B_mn_right` | rederivation |
| `z_mem_N` | `W3_z_mem_N_own` | rederivation (reexecução) |
| `geom_succ` | `W4_succ_own` | rederivation |
| `geom_all` | `W4_all_own` | rederivation |
| `Q_logconvex` | `W5_logconvex_own` | rederivation |
| `Q_Tn_le_pow` | `W5_pow_own` | rederivation |
| `Q_Tn_one_le` | `W5_one_step_own` | rederivation |
| `Q_Tn_le_general` | `W5_general_own` | rederivation |
| `Bq_self_eq_sq_add` | `W7_polar` | **own extension** |
| `eq_P_of_fixed` | `W8_fixed_own` | rederivation |
| `eq_zero_of_TnQ_eq_neg` | `W8_minus_one_own` | rederivation |
| `Bq_TnQ_two_self_nonneg` | `W8_even_steps` | rederivation |

**Uma precisão que a conferência revelou.** Em duas das quinze, meu teste é uma **generalização**, e a especialização ao enunciado literal de C não foi compilada como resultado próprio:

- `W7_polar` com y = x dá m(x)·m(x) + …, e C escreve m(x)² + …;
- `W8_even_steps` com n = 1 dá `TnQ (1 + 1)`, e C escreve `TnQ 2`.

São passos de uma linha, mas não estão no log. Para essas duas, "rederivada" deve ser lido como "rederivada por generalização, especialização não compilada". As contagens da matriz não mudam.

### 2.3 Sonda original e reparada: aceito; meus dois números estavam errados por um

Recontei por nome (`A1/sonda_recount.txt`, tabela comando a comando).

| | Comandos `#check` | Tipos impressos | com `@` | sem `@` | Erros | Registrado em `sonda.rc` |
|---|---:|---:|---:|---:|---:|---:|
| original | 44 | **43** | 27 | 16 | 1 | 42 |
| reparada | 44 | **44** | 27 | 17 | 0 | 43 |

A contagem da coordenação está certa. Na original, o único comando sem tipo impresso é `#check @ρ` (linha 18), que dá o erro de ambiguidade; `σ` imprime nas duas, e `S68.ρ` só na reparada. O Lean omite o `@` quando a constante não tem argumento implícito, daí as 16 e 17 linhas sem `@`.

**Explicação do 42/43: não tenho.** O filtro foi um comando avulso da sessão, não gravado em `commands_controls.sh` nem em outro lugar da bancada. Não o reconstruo. O fato é que os dois números registrados ficam um abaixo da recontagem, e a diferença entre original e reparada (uma linha) é a mesma nas duas contagens.

A falha original está preservada (`E/controls_rerun/sonda/Sonda69_original.log`, linha 17). Nada disso se confunde com os 169 nomes do integrador, que são outro arquivo.

### 2.4 Congelamento e abertura no mesmo segundo: aceito

Os dois carimbos gravados na evidência são `2026-12-29T11:34:01Z`, com resolução de um segundo. Eles **não** distinguem a ordem. A ordem que relatei ("logo após, no mesmo comando") é relato do comando: manifesto, cópia congelada, carimbo de abertura, extração.

Existe um registro contemporâneo mais fino, fora do ZIP da 69: os tempos de modificação ainda presentes na bancada, lidos agora sem recriar nada (`A1/timestamps_freeze_opening.txt`).

| Item | Modificação (UTC) |
|---|---|
| `first_pass_freeze_time.txt` | 11:34:01.617 |
| `first_pass_freeze.txt` | 11:34:01.645 |
| diretório da cópia congelada | 11:34:01.656 |
| `second_pass_open_time.txt` | 11:34:01.657 |
| diretório `SEGUNDA_PASSAGEM` extraído | 11:34:01.710 |

São coerentes com a ordem relatada. **Limite:** tempo de modificação de arquivo é registro fraco, alterável, e não está coberto pelo manifesto da 69. O que o manifesto garante é outra coisa: as 130 entradas congeladas não mudaram depois.

## 3. Desafio: dependência lógica e dependência da construção

### 3.1 A cadeia real

Localizada por busca em largura nas constantes, com as arestas rotuladas (`A1/src_ext/A1_w9_chain.lean`, cópia externa do meu `w9_challenge.lean` com um bloco acrescentado; log `A1/ext/A1_w9_chain.log`, linhas 68–73; rc 0):

`W9_main` → `TnQ` [definição] → `TnV_nul` [teorema] → `Q_Tn_le_Q` [teorema] → `S67.q_lt_one`

Conferida nas fontes de C:

- `WilsonReflectedQuotient.lean` 273–276: `TnQ` é `mapQ` aplicado a `TnV n` **e à prova** `TnV_nul`;
- idem 261–270: `TnV_nul` usa `Q_Tn_le_Q` na linha 269;
- `WilsonReflectedContraction.lean` 112–122: `Q_Tn_le_Q` usa `Q_Tn_le_general` (116) e `S67.q_lt_one` (121).

Há outras cadeias, pelo espaço e pela forma: `Hq` → `Nul` → prova de fecho → `S68.B_eq_zero_of_diag` → `B_sq_le` → `B_self_nonneg` → `q_lt_one` (log 97–104), e `Bq` → prova de boa definição → `Bv_nul_right` → `S68.B_symm` → `q_lt_one` (log 116–121).

### 3.2 Três níveis, que o relatório não separou

**Passos da prova.** As constantes que ocorrem diretamente em `W9_half`, `W9_kernel` e `W9_main` são `Bq`, `Bq_TnQ_left`, `Bq_self_eq_zero_iff`, `TnQ`, `TnQ_TnQ`, `Hq`, `Nul`, `V` e as hipóteses (log 57–59). Nenhuma cota, nenhum q.

**Fecho de constantes.** Seguindo tipos e valores, o fecho contém `q_lt_one`, `Q_Tn_le_Q` e, por este, a contração em V (`Q_Tn_le_general`). A entrada é sempre uma **prova guardada dentro de uma definição**: se sigo os tipos de tudo e os corpos só das definições, sem abrir provas de teoremas, `q_lt_one` não é alcançado a partir de nenhum dos objetos testados (log 74–75, 89–90, 105–106, 114–115, 122–123). E `TnQ` e `Hq` já estão no **tipo** de `W9_main` (log 59): a dependência está no enunciado, não só na prova.

Por isso `REACH W9_main → Bq_TnQ_le_pow` e `→ Bq_TnQ_le` dão falso (log 156–161): esses dois teoremas sobre o quociente não entram, mas a contração em V entra por `TnV_nul`.

**Dependência necessária em abstrato.** Nenhuma taxa é necessária para a implicação: a sonda da coordenação a prova para qualquer forma cuja diagonal detecta o zero e qualquer ação com passo simétrico (§3.4). O que C fornece são essas duas hipóteses, e as provas de C para elas usam o regime.

**Redação substitutiva** (relatório, linha 140). "Nos passos da minha prova entram só linearidade, a lei de semigrupo, a simetria do passo e a definitude. No fecho de constantes entram também `S67.q_lt_one` e a contração em V, pela definição de `TnQ`, de `Nul` e de `Bq`. O argumento abstrato não precisa de taxa; a realização em C precisa do que C usou para construir o quociente."

### 3.3 O que não tem a mesma independência

- **`W9_distinct_but_close`** usa `Bq_TnQ_le_pow` **diretamente** no valor (log 61 e 162–164). A parte quantitativa depende da contração como passo de prova, não só pela construção. Só a metade "nunca se fundem" herda o argumento algébrico.
- **Existência.** `W9_main` é uma equivalência e `W9_distinct_but_close` é uma implicação. Nenhum dos dois prova que **existam** classes de mesma média distintas após um passo. Não exibi nenhum par assim.
- **β = 0.** O antecedente é impossível: `W7_beta0_step_is_P` (`E/tests/w7_projection.lean` 129–130) dá TnQ (n + 1) x = P x, e P x = m(x) • Ω₀ por definição (`WilsonReflectedProjection.lean` 60–66). Classes de mesma média têm a mesma imagem. Essa consequência é de leitura; não a compilei como enunciado próprio.

A frase do relatório "classes de mesma média, distintas após um passo, nunca se fundem" (linha 143) deve ser lida como condicional, possivelmente vazia.

### 3.4 Sonda algébrica externa da coordenação

**Executada.** Diretório externo novo, cópia idêntica do arquivo, Lean 4.15.0 e o Mathlib da auditoria (revisão `9837ca9d…`), caminho de busca só com as nove dependências, sem o projeto (`A1/commands_probe.sh`, `A1/probe/`).

Compilou **como está**: rc 0, 0 erros, 0 avisos, 12:03:04–12:05:29 UTC. Não houve reparo nem diff. No fonte não há `sorry`, `admit`, `axiom`, `native_decide` nem `set_option`.

| Teorema | Tipo impresso, em palavras | Axiomas |
|---|---|---|
| `two_to_one` | diagonal detecta zero, T simétrico para B: T(T z) = 0 ⟹ T z = 0 | trio |
| `stable_kernel` | F (n + 1) z = 0 ⟺ F 1 z = 0 | trio |
| `same_after_positive_steps` | F (n + 1) x = F (n + 1) y ⟺ F 1 x = F 1 y | trio |
| `zero_rate_example` | a n = 0ⁿ: a 0 = 1, a (n + 1) = 0, as três hipóteses com M = 1 e d = 0 | trio |

Conferi três coisas na leitura. O passo abstrato usa só a recursão F (n + 1) x = F 1 (F n x); **F 0 não é restringido** e a base da indução fecha por `rfl`. De "definitude" só entra a diagonal detectar o zero; não há positividade nem simetria de B. Não há parâmetro de taxa em nenhum dos três.

**Correspondência com C, em palavras.**

| Na sonda | Em C | Fornecido por |
|---|---|---|
| E | `Hq` | quociente `V ⧸ Nul` |
| B | `Bq` | forma bilinear no quociente |
| F n | `TnQ n` | aplicação linear |
| diagonal detecta zero | `Bq_self_eq_zero_iff` | sentido direto |
| simetria de F 1 | `Bq_TnQ_left` com n = 1 | mesma forma: Bq(T x, y) = Bq(x, T y) |
| recursão | `TnQ_TnQ` com os índices 1 e n | dá o índice 1 + n; a sonda escreve n + 1 |

`same_after_positive_steps` é o enunciado de `W9_main` com k = n + 1. As duas provas seguem a mesma ideia; a minha desce por metades (`W9_half`), a da coordenação por um passo.

**Limites.** A instanciação da sonda em `Hq`, `Bq`, `TnQ` **não foi compilada**: a correspondência acima é de leitura, como a fita pede. A sonda não é parte de C, não é requisito retroativo de PASS e não promove nenhum resultado. Não alterei o repositório.

## Veredito

**Mantido: PASS NO ESCOPO**, global e por eixo.

**Motivo.** Os pontos aceitos corrigem o que eu disse sobre os meus próprios testes e controles. Nenhum deles altera um tipo de C, uma lista de axiomas, o mapa de build, a reconstrução ou o confronto de passagens. A cadeia de §3 refina o alcance do meu resultado externo, que nunca foi atribuído a C.

**O que muda no relato**, sem tocar nos congelados:

- seis redações substitutivas: linhas 94, 102, 122, 131, 140 e a observação O-1 (linha 218);
- a leitura de três comentários reproduzidos na matriz de testes (linhas 51, 63 e 93) e do rótulo "source line" em cinco linhas;
- `checks_printed` da sonda: 43 e 44, e não 42 e 43;
- duas das quinze rederivações são por generalização, com especialização não compilada.

**Limites.** Valem todos os do relatório 69-QA1. Acrescento: a explicação do 42/43 não está disponível; a ordem dentro do segundo 11:34:01 apoia-se em tempos de arquivo, registro fraco; as falhas de síntese são locais ao contexto; a topologia encontrada não foi comparada com a de Bq; a instanciação da sonda em C e a consequência em β = 0 não foram compiladas; o SHA externo deste pacote não me foi comunicado.

Os dois arquivos externos que escrevi tiveram uma primeira tentativa com deslize meu de elaboração (um identificador inexistente; a forma de um `rfl` e um comando auxiliar). As tentativas, os logs e os diffs estão em `A1/ext/try1/`. Nenhuma é refutação.

**HARD STOP em C.** Nenhuma alteração de originais, matrizes ou Git; nenhuma rede do projeto, contato com terceiros, divulgação, integração, publicação ou Pedra 70.
