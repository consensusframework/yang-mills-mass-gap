# RELATÓRIO 63-QA1 — reprodução independente da Pedra 63 (comparação de uma correlação de quadrados entre volumes e seu limite)

Data (UTC): 2026-12-15. Alvo exclusivo: C = `50dec45890f977c4d75d85f750292b76a330d63c` (`stone63`), pai único F = `57893cf2d46ef7b8c58b569c0cdc87171638f3fa` (v62, tag `zenodo-v62`).

## 0. Veredito

| Eixo | Veredito | Base |
|---|---|---|
| Custódia | **PASS** | transporte 22/22; candidato reconstruído pelo bundle sobre F; diff byte-idêntico; oito arquivos de conveniência iguais aos objetos do checkout; v62 lida no remoto |
| Execução (elaboração) | **PASS** | rebuild limpo próprio: 130 Built distintos / 0 Replayed, 0 erros, 114 blocos de aviso iguais aos da QA1-62, nenhum novo; 678 saídas de axiomas = 509 herdadas com mapa preservado + 169 novas |
| Matemática (correção do enunciado-alvo) | **PASS** | os seis pontos da fita reobtidos por testes próprios; nenhum defeito encontrado |
| Documentação | **PASS, com quatro imprecisões no material do construtor** | nenhuma toca o candidato; ver §7 |
| **Global** | **PASS NO ESCOPO** | alcance e limitações no §8 |

Executei Lean e recompus o alvo; "reprodução" se aplica. Nenhum parecer externo foi lido.

## 1. Modelo, ambiente, informação prévia

- Auditor: Claude, modelo configurado `claude-fable-5-2` (o modelo que atende cada turno pode diferir); sessão `session_01KpRqfAYRvBbhSFLQNwVLmV`, a mesma das QA1 60–62. O construtor declara Claude Fable 5.1, sessão `session_01SoPXJpDY3ddGcqWiSeimbQ`. Mesma família, outra instância.
- **Não é revisão cega.** Auditei as Pedras 52–62. Antes do meu build li a fita, `CUSTODIA.md`, `RECONSTRUIR.md`, os cinco módulos e a mensagem do commit; a fita e a mensagem trazem os números de referência (130/0, 114, 509 + 169).
- Primeira passagem congelada em `PRELIMINARY_CONCLUSIONS_first_pass.md` antes de abrir qualquer conteúdo de `SEGUNDA_PASSAGEM`; até então, só validação mecânica de hashes e nomes. Instruções em arquivos históricos não foram seguidas; o único mandato foi a fita da raiz.
- Somente leitura sobre o candidato. Push desabilitado no clone. Nenhum olean do construtor usado. Não rodei o `reconstruir.py` do transporte; li-o e usei a rota manual com o meu clone.

## 2. Custódia

| Item | Referência | Observado |
|---|---|---|
| ZIP de transporte | — | 7.434.156 bytes, SHA-256 `5c38a3d56092356c3b6de4b6052d5dcbee6ef1df59df1e79c05a6c0fbd2b8099`; 23 arquivos, CRC OK, caminhos seguros e únicos |
| `MANIFESTO_SHA256.txt` | sem auto-inclusão | 22/22, cobertura exata |
| Bundle / diff | `d1f7e56f…5fd7` / `33d876e1…eb7b` | iguais; `git bundle verify` OK; diff reproduzido **byte-idêntico** |
| C / pai único | `50dec458…` / F | iguais |
| Árvores raiz / Phase3 / LatticeGauge | `c29c4925…` / `f39cd2bf…` / `0029b3a1…` | iguais |
| `GIT/ARQUIVOS.tsv` | 8 arquivos | 8/8: modo 100644, blob, bytes e SHA-256 iguais aos objetos do checkout e às cópias em `FONTES/` |
| Diff | seis caminhos, +2118/−1 | +844, +302, +267, +539, +165 nos cinco módulos; +1/−1 no `lakefile.toml` (cinco globs ao fim); `git diff --check` limpo |
| Módulos anteriores | 125 intactos | árvore idêntica à de F fora dos cinco arquivos; nenhum outro caminho alterado; `fsck` limpo |
| `STONE63L_evidence.zip` | 1.004.697 B, `a9bff54e…f966` | igual; 84 entradas (67 arquivos + 17 pastas), CRC OK, sem duplicatas; manifesto 66/66 com prefixo, sem auto-inclusão; bundle, diff, adendo e os seis arquivos finais iguais ao Git |
| `RELATORIO_63-L.md` / `ADENDO_63-A-C1.md` | — / `9d55b76a…fd80` | 9.495 B `80c56ba4…2a84` / 7.285 B, igual |
| Transporte histórico da 63-L | `6f7329ca…f318` | igual; manifesto 8/8 |

Remoto, lido hoje sem escrita: `refs/heads/main` = `refs/tags/zenodo-v62` = F. Nenhuma ref `stone63` remota. Pack auxiliar: mesma árvore `4ab5fa93…` e mesmo objeto de commit de F.

Assinatura: `gpgsig` SSH **presente**; `git verify-commit` falha sem `allowedSignersFile`. Identidade do signatário **não autenticada**.

## 3. Execução

Bancada: o contêiner das QA1 60–62. Lean 4.15.0 (`11651562caae`), Lake 5.0.0. Manifesto `c376bbe9…1227` igual antes das dependências, antes e depois do build; sem `lake update`. Origem do cache: `.lake/packages` copiado do worktree da QA1-62 desta bancada (cache comunitário da Mathlib de 22/11); nove revisões iguais ao manifesto, limpas; não recompiladas do fonte. Sem oleans prévios do projeto.

Comando `lake build` em `Phase3`, primeira e única tentativa, 17:03:28Z → 17:15:17Z, retorno 0, 709 s. Log com SHA-256 `41423b64f9341b76142233ad2a59e661adf2e29aa7922c8d9638ce478e7b9a4e`.

| Medida | Referência | Observado |
|---|---|---|
| Alvos do projeto | 130 Built distintos, 0 Replayed | 130 / 130 distintos / 0 |
| Alvos das dependências | à parte | 0 Built / 0 Replayed |
| Erros | 0 | 0 |
| Avisos | 114 blocos, por inteiro e com multiplicidade, iguais à QA1-62 | 114 = 114, multiconjunto igual; nenhum novo; 0 nos cinco módulos |

Baseline na árvore de F: pasta `docs/audits/stone62/` 15/15; `QA1_62_evidence.zip` `a7bd100e…d115`, manifesto interno 53/53; log `448b494f…3074`.

**Saídas de axiomas** (`analyze_build.py`; trata lista em uma linha, multilinha, "does not depend on any axioms", apóstrofos e Unicode):

| | Valor |
|---|---|
| Saídas / nomes distintos / repetidos | 678 / 678 / nenhum |
| Multilinha / sem axiomas / com apóstrofo / com Unicode | 171 / 10 / 3 / 6 |
| Axioma fora de {`propext`, `Classical.choice`, `Quot.sound`}; `sorryAx` | nenhum; 0 |
| Herdadas | 509, mesmos nomes e **mesmo mapa nome → axiomas** do log da QA1-62 |
| Novas | 169 esperadas, 169 presentes, cada uma uma vez, emitidas pelo módulo que as declara (64 + 30 + 16 + 49 + 10) |
| Conjuntos nas 169 | trio 117; {`propext`, `Quot.sound`} 35; {`propext`} 9; vazio 8 |

Para cada nome dos cinco módulos verifiquei o tipo completo (`#check @`, em `tests/t0_certificates.log`) e a certidão por fora; as 169 coincidem com as saídas in-file do meu rebuild.

**Contagens.** Nesta pedra as três contagens coincidem: 169 declarações (126 `theorem`, 23 `def`, 13 `noncomputable def`, 7 `abbrev`) = 169 linhas casadas pela regex do README = 169 comandos `#print axioms`, exatamente um por nome. README: 130 módulos / 43.900 linhas / 2.195 linhas de declaração / 678 comandos; base 125 / 41.783 / 2.026 / 509. Testes externos não entram nessas contagens.

Higiene (código, depois do cabeçalho): 0 ocorrências de `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `implemented_by`, `set_option`, `maxHeartbeats`, `maxRecDepth`, `partial`, `nolint`, `@[simp]`, `example`, `#check`, `#eval`. As palavras `sorry`, `native_decide` e `set_option` aparecem uma vez em cada módulo, na linha "Hygiene:" do cabeçalho, em comentário. Nenhum limite foi alterado.

## 4. Matemática — primeira passagem

Li os cinco módulos inteiros (2.117 linhas). Testes próprios em `tests/t1…t6`, fora da árvore, importando só a API publicada; todos fecham com retorno 0. Para cada ponto digo se **rederivei**, **apliquei** ou só **li**; a matriz de declarações traz isso nome a nome.

**1. Janela.**
- M = N: os casts são a identidade e a janela transportada é a própria janela. Janela vazia: é `Good`, não tem faces, transporta para o vazio. *Rederivei.*
- Tamanhos distintos (3 → 5): o cast comuta com o `shift` em todo sítio longe da costura (verificação exaustiva) e **falha na costura**. *Rederivei.*
- Necessidade de `Good`: com a janela igual ao toro inteiro (M = 1, N = 2) a imagem de uma face **não** é face da janela transportada; uma caixa com B + 1 = M não é `Good`. A hipótese B + 2 ≤ M é o que mantém as origens fora da costura. *Rederivei, com contraexemplos.*
- Faces, polímeros, compatibilidade, famílias e pesos nos dois sentidos. *Apliquei; a combinatória de famílias e pesos eu li, não rederivei.*
- Igualdade restrita: reobtive-a dos dois transportes de gás, numerador e denominador separadamente. **Hipóteses exatas:** M ≤ N, `Good W`, concordância das duas marcas em configurações que concordam em W, suporte transportado. β e χ são arbitrários — sem mensurabilidade, sem regime, sem majorante.
- Normalização: a integral sobre as coordenadas fora da janela vale 1 porque μm é de probabilidade; por isso a integral no toro iguala a integral nas coordenadas da janela.
- **A igualdade é formal.** Provei que, com denominador zero, o funcional restrito vale 0; logo a igualdade entre volumes não permite inferir denominador positivo, integrabilidade ou existência de densidade.

**2. Geometria.**
- Costura com B + 2 = L (L = 7, B = 5): a profundidade vai de 0 em L − 1 a 1 em 0; o passo de uma unidade vale para todo t. Quando a caixa excede o toro (L = 3, B = 4) o passo **falha**. *Apliquei e rederivei por cálculo.*
- R = 2, k = 1, M = 7: reobtive a separação de parâmetro 3 com as seis profundidades calculadas e o lema de caminhada, sem `boxSeparated`. Toda caminhada tem comprimento ≥ 2. **Este teste discrimina comprimento.**
- R = 0, k = 1, M = 3: o teorema dá parâmetro 1, que vale para quaisquer regiões. **Este teste não discrimina comprimento.** Provei ainda que ali o parâmetro 2 é falso: uma plaqueta toca o exterior e, pela costura, o quadrado — caminhada de comprimento 0.
- Segunda face e suportes: a separação é de `S` ao exterior da caixa. Vale também em k = 0, com os dois quadrados coincidentes; nenhuma separação entre os dois quadrados é suposta.

**3. Observável físico.**
- No nível de funções, por `rfl`: o caminho é o `sqLoop` da v62, τ é `translate dir2` com a mesma orientação, `F` é o `wilsonLoop` da v62 e `c_L(k)` é a `truncatedCorrelation` da v62 do par do predicado na origem.
- O produto `H` lê as duas faces na **mesma** configuração (`rfl`).
- c = p − u²: reobtive, com indução própria para a invariância da expectativa completa. Recentramento conjunto: apliquei, e calculei os sítios recentrados num caso.
- Estimativa de c: reobtive-a das duas comparações (produto e uma face), sem a capstone final. Constantes: suporte da união ≤ 8, sem disjunção; custo de u² igual a 2·4e^{32/113}; K = 4e^{64/113} + 8e^{32/113}; E(R) = e^{−(R+1)/2} é positivo, ≤ 1 e estritamente decrescente.

**4. Quantificadores.**
- A hipótese de primeiro nível é 2R + k + 2 ≤ M ≤ N, com 1 ≤ k.
- De 4R + 3 ≤ M e 2k ≤ M segue 2R + k + 2 ≤ M. O que fecha é a integralidade: nos reais só se obtém ≤ M + 1/2. Com 4R + 2 no lugar de 4R + 3 a implicação é falsa. *Rederivei.*
- (1,7,3) e (1,8,4) estão na janela. **(1,6,3) não está**, embora 2k = M: a meia-volta sozinha não basta; em M = 6, k = 3 só a margem R = 0 está disponível.
- k = M: c_M(M) = c_M(0), sem nenhuma hipótese analítica; e k = M está fora do domínio (2M ≤ M é falso), assim como k = 0.

**5. Limite.**
- Cauchy próprio na sequência **inteira** de lados n + 1: escolhe-se R a partir de ε antes dos dois volumes; depois todo par m, n ≥ max(4R + 3, 2k) serve. A troca da ordem dos dois volumes é a simetria de |a − b|. *Rederivei, com cauda própria por outra rota.*
- Existência e unicidade do valor escalar; identificação com `cinf`. O valor não depende de quais provas das hipóteses se fornecem.
- Erro no volume finito: segundo volume ao limite com M e k fixos, índice eventual n ≥ M. Decaimento: a cota da v62 passada ao limite, índice eventual n + 1 ≥ 2k. *Rederivei ambos sem as capstones.*
- 0 ≤ β ≤ 1/40000, χ mensurável e |χ| ≤ 1 entram só pelos teoremas das v50–51 e v62; as instâncias sobre G e μm são as daqueles teoremas.
- O módulo não afirma nada sobre k = 0, estado de Gibbs infinito, unicidade de estado, contínuo, gap ou reparo do predicado periódico. `cinf` só existe com a prova de 1 ≤ k.

**6. Controle quantitativo independente — consequência nova, minha, fora do candidato.**
- ∀ ε > 0 ∃ M₀ independente de k tal que, para todo M ≥ M₀ e todo 1 ≤ k ≤ ⌊M/2⌋, |c_M(k) − c∞(k)| < ε. Provado em Lean (`T6_uniform`).
- **Todo M ≥ 59**, R = 14, mesma faixa de k: erro absoluto < 1/100 (`T6_M59`); também entre dois volumes finitos M, N ≥ 59.
- Cálculo por desigualdades racionais exatas, sem ponto flutuante: e^{32/113} < 1,328 (Taylor com resto), K < 17,68, e^{3/2} ≥ 4,47 (soma parcial), E(14) < 1/1784.
- Do candidato usei só `abs_c_sub_cinf_le`, `abs_c_sub_c_le_uniform`, `K`, `E` e suas positividades.

## 5. Segunda passagem — confronto

- **Log limpo do construtor** (`03f26993…`): 130/0, 678 saídas; o mapa nome → axiomas é idêntico ao meu; 509 herdados iguais à baseline; 114 blocos de aviso iguais. Dependências: 1.332 Replayed lá, 0 aqui (fonte × cache).
- **`T63L_api_tests.lean`** (`055b2bb2…`), reexecutado sem alteração contra os módulos importados: retorno 0, 0 erros, 0 avisos, 18 certidões. A saída do Lean é idêntica a `tests_attempt4.log`; o log dele termina com quatro linhas de `time`, o meu com uma linha `exit=`. Tipos, nomes e as 194 assinaturas conferem (169 + 25).
- O arquivo externo tem **23 teoremas e 2 definições**; 18 têm `#print axioms` individual. Os sete sem comando são `cubeLinks`, `faceA`, `control_touches_both`, `tau_is_translate_dir2`, `facePath_is_sqLoop`, `F_is_wilsonLoop_sqLoop`, `exp_sub_le`. Inspecionei-os por nome em **cópia privada** (`tests/t8…`): todos dentro do trio. **Esse resultado é da QA1, não do pacote recebido.** Ausência de comando individual não é ausência de elaboração: os sete foram elaborados na execução original.
- **Adendo 63-A-C1:** censo 67 × 66 confere (log C1 com 67 assinaturas e 67 certidões; τ com `[propext, Quot.sound]`; histórico com 66). Tipos de T6–T8 na L conferem com o que o adendo descreve: T6 e T7 sem parâmetros; T8 só com `G`, `Group`, `MeasurableSpace`, μm, M, β, χ.
- **Matriz A → L:** 169 linhas; nomes, tipos, linhas e certificados iguais ao meu inventário. 129 só renomeadas; 33 com `omit` (31 puras + 2 que também mudaram binders); 9 com hipótese retirada. As nove são `integral_eq_integral_window`, `integral_eq_of_window_agree`, `polymerWeight_image`, `markedRawFamilyWeight_lift`, os três `…_transport`, `restricted_eq` e `restricted_H_eq`. As hipóteses retiradas eram de mensurabilidade; os módulos compilam sem elas e meu T1f confirma que a igualdade de transporte vale com χ arbitrário. Nenhum enunciado ficou mais fraco.
- **`agree_iff`:** a mudança é real. No primeiro build dirigido a saída é o trio; do segundo em diante e no build limpo, `[propext, Quot.sound]`. A única mudança textual naquela declaração é a linha `omit`. Em experimento privado meu (`tests/t7…`), o mesmo enunciado com um binder `MeasurableMul₂ G` no tipo dá o trio, e sem ele não. Isso é compatível com a explicação do construtor; não afirmo mais do que isso sobre a causa.
- **Cota M = 59 do construtor:** `M59_within_one_percent` prova erro absoluto < 1/100 para M = 59 e k ≤ 29. É prova externa, não do repositório, e não mede a correlação nem dá porcentagem relativa. O majorante racional dele (via 2,718) é ligeiramente maior que K·E(14) ≈ 0,00977, como a coordenação notou. Meu T6 cobre todo M ≥ 59.

**Quem fez o quê:** provado nos módulos — as 169 declarações. Testado externamente pelo construtor — `T63L_api_tests.lean`. Rederivado por mim — o marcado "REDERIVOU" na matriz de testes. Conferido pela coordenação por leitura — as observações de `LEIA_AGORA.md`, que verifiquei por conta própria abaixo.

## 6. Achados sobre o candidato

Nenhum defeito. Três observações, sem efeito no veredito:

| # | Onde | Observação | Efeito |
|---|---|---|---|
| O-1 | `boxSeparated`, R = 0 | o parâmetro R + 1 = 1 é vácuo; a comparação analítica continua válida com E(0) | nenhum; o cabeçalho já diz que a perda de uma unidade não é reivindicada ótima, e em R = 0, L = 3 o parâmetro 2 é falso (meu T2c) |
| O-2 | `cinf`, linha 103 de `SquareCorrelationLimit.lean` | recebe as provas das hipóteses como argumentos | nenhum; o valor não depende delas (`rfl`) |
| O-3 | `K`, `E` | conta minha, fora do Lean: K ≈ 17,7, e K·E(R) só fica abaixo de 2 a partir de R = 4, isto é, M ≥ 19 na faixa uniforme | nenhum; delimita a utilidade numérica, não a correção |

## 7. Precisão documental do material do construtor

Nenhum destes itens altera o candidato. Não emito errata em nome de outro autor.

| # | Arquivo | Imprecisão | Evidência |
|---|---|---|---|
| D-1 | `analysis/cert_map_clean.tsv`, `analysis/warnings_and_certs_vs_QA1_62.txt` | registram **675 / 506**; o log bruto tem **678 / 509**. Faltam os três nomes herdados terminados em apóstrofo: `activityRestrictedMarkedGas_eq_sum_core_mul_restricted'`, `ActivityProfileOptimalCover.budget_nonneg'`, `ActivityProfileOptimalGeometry.ofReach'` | conferido nos dois logs por nome; os três estão no log do construtor e no meu, com o trio. O relatório §4 diz 678 / 509, que é o correto, mas os dois arquivos derivados não o sustentam |
| D-2 | `commands/analyze_warnings.py` | compara cabeçalhos de aviso ordenados, não blocos integrais | minha comparação por blocos completos e multiplicidade dá o mesmo resultado (114 = 114) |
| D-3 | `ADENDO_63-A-C1.md` §4 | diz que a forma R + k ≤ B e o lema `shiftAll_shift2_origin` entraram na tentativa 2; entraram na **tentativa 3** | tentativas 1–3 preservadas: nas 1 e 2 os três enunciados trazem R + k + 1 ≤ B e o lema não existe; na 3 trazem R + k ≤ B e o lema existe. A mudança de ordem de `shiftAll` é mesmo da tentativa 2 |
| D-4 | `RELATORIO_63-L.md` §4 | "certificados dos 18 teoremas do arquivo": o arquivo tem 23 teoremas e 2 definições; 18 têm comando individual | contagem no fonte; ver §5 |

Conferências sem divergência: os tipos finais pedem R + k < M em `castSite_baseB` e R + k + 1 < M em `sqSupport_cast_B` e `S_cast`, e as condições usadas nas provas continuam satisfeitas (os módulos compilam). `MAPA_COORDENACAO_678.tsv`: 678 linhas (509 + 169), sem divergência com o meu rebuild; é extração da coordenação a partir do log do construtor, não outro build.

## 8. Tentativas, limitações, estado final

- Tentativas minhas, preservadas em `tests/attempts/`: `t1` precisou de cinco execuções — um teste concreto com literal numérico estourava a recursão na elaboração; reescrevi-o em forma geral, sem alterar limites. Os demais arquivos fecharam na primeira execução.
- Meus testes emitem alguns avisos próprios (variáveis de seção não usadas, um nome obsoleto); não tocam o candidato.
- Assinatura do commit presente, não autenticada. Dependências de cache pré-compilado. Mesma família de modelos, com exposição prévia aos números de referência. Uma bancada, uma versão de Lean.
- A combinatória do transporte de famílias e pesos eu li e apliquei; não a rederivei.
- Alcance: limite escalar de c_L(k) para k ≥ 1, no regime 0 ≤ β ≤ 1/40000, |χ| ≤ 1, espaçamento fixo. Nada aqui diz respeito a estado de volume infinito, limite contínuo, gap ou `HasLatticeMassGap`.

Estado final, reconferido: C `50dec458…` e F `57893cf2…` inalterados; árvore raiz `c29c4925…`; worktree limpo; manifesto `c376bbe9…`; `origin/main` = `zenodo-v62` = F; nenhuma ref remota `stone63`; push desabilitado; ZIP de transporte intacto (`5c38a3d5…`). Nenhuma escrita remota. Parecer não compartilhado com outro revisor.

**HARD STOP no SHA auditado `50dec45890f977c4d75d85f750292b76a330d63c`.**
