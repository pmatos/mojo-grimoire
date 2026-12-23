/-!
The grapheme clusters of a text (#1820): what a reader calls its characters.

They are the extended clusters of Unicode's UAX #29: a letter with its accents,
a syllable of Hangul, `\r\n`, a flag and a joined emoji are one each. The
tables are observations of the pinned Mojo, independent of the host's Unicode
version: for each codepoint, the class that explains how many clusters it makes
with others. To reproduce them, build and run this program.

```
from std.collections.string import Codepoint


def n(s: String) -> Int:
    return s.count_graphemes()


def kind(c: String) -> String:
    var accent = String(chr(0x301))
    var zwj = String(chr(0x200D))
    var face = String(chr(0x1F600))
    var ka = String(chr(0x915))
    var virama = String(chr(0x94D))
    var lead = String(chr(0x1100))
    var vowel = String(chr(0x1161))
    var tail = String(chr(0x11A8))
    if n(c + accent) == 2:
        return "return" if n(c + "\n") == 1 else "control"
    if n("a" + c) == 1:
        if n(face + c + face) == 1:
            return "joiner"
        if n(face + c + zwj + face) == 2:
            return "spacing"
        if n(ka + c + ka) == 1:
            return "linker"
        return "extend" if n(ka + c + virama + ka) == 1 else "extendOnly"
    if n(c + "a") == 1:
        return "prepend"
    if n(c + chr(0x1F1E6)) == 1:
        return "flag"
    if n(c + lead) == 1:
        return "lead"
    if n(c + vowel) == 1:
        return "vowel" if n(vowel + c) == 1 else "syllableOpen"
    if n(c + tail) == 1:
        return "tail" if n(tail + c) == 1 else "syllable"
    if n(face + zwj + c) == 1:
        return "picture"
    if n(ka + virama + c) == 1:
        return "consonant" if n(c + virama + ka) == 1 else "consonantRight"
    if n(c + virama + ka) == 1:
        return "consonantLeft"
    return "other"


def main():
    var first = 0
    var last = -2
    var current = String("other")
    for index in range(1114112):
        if 55296 <= index and index < 57344:
            continue
        var k = kind(String(chr(index)))
        if k == current and last == index - 1:
            last = index
            continue
        if current != "other":
            print(first, last, current)
        first = index
        last = index
        current = k
    if current != "other":
        print(first, last, current)
```

It prints 1,479 ranges, and its output has the SHA-256
159bbf16441e4fed8f6caf84acbd77995f65d079c2a3a3c643837fca04f42a0b.
The syllables of Hangul among them follow from their numbers.
-/

namespace MojoGrimoire.Core

/-- What a codepoint does at the boundary of a cluster. A `linker` and an
`extend` extend the cluster before them, a `linker` joining two consonants
too; a `joiner` joins two pictures. The `lead`, `vowel` and `tail` are parts
of a syllable, a `syllable` a whole one, and `syllableOpen` one that a tail
can end. -/
inductive ClusterClass where
  | other | control | carriage | extend | linker | joiner | spacing | prepend
  | flag | picture | consonant | lead | vowel | tail | syllableOpen | syllable
  deriving DecidableEq

/-- The codepoints of each class but the whole syllables, each range as its
first codepoint and how many follow. -/
def clusterRanges : List (ClusterClass × Array (Nat × Nat)) :=
  [
  (.control, #[
    (0, 12), (14, 17), (127, 32), (173, 0), (1564, 0), (6158, 0), (8203, 0), (8206, 1), (8232, 6), (8288, 15), (65279, 0), (65520, 11), (78896, 15),
    (113824, 3), (119155, 7), (917504, 31), (917632, 127), (918000, 3599)]),
  (.carriage, #[
    (13, 0)]),
  (.joiner, #[
    (8205, 0)]),
  (.flag, #[
    (127462, 25)]),
  (.lead, #[
    (4352, 95), (43360, 28)]),
  (.tail, #[
    (4520, 87), (55243, 48)]),
  (.vowel, #[
    (4448, 71), (55216, 22), (93539, 0), (93543, 3)]),
  (.linker, #[
    (2381, 0), (2509, 0), (2765, 0), (2893, 0), (3149, 0), (3405, 0)]),
  (.prepend, #[
    (1536, 5), (1757, 0), (1807, 0), (2192, 1), (2274, 0), (3406, 0), (69821, 0), (69837, 0), (70082, 1), (70609, 0), (71999, 0), (72001, 0),
    (72250, 0), (72324, 5), (73030, 0), (73474, 0)]),
  (.consonant, #[
    (2325, 36), (2392, 7), (2424, 7), (2453, 19), (2474, 6), (2482, 0), (2486, 3), (2524, 1), (2527, 0), (2544, 1), (2709, 19), (2730, 6), (2738, 1),
    (2741, 4), (2809, 0), (2837, 19), (2858, 6), (2866, 1), (2869, 4), (2908, 1), (2911, 0), (2929, 0), (3093, 19), (3114, 15), (3160, 2),
    (3349, 37)]),
  (.picture, #[
    (169, 0), (174, 0), (8252, 0), (8265, 0), (8482, 0), (8505, 0), (8596, 5), (8617, 1), (8986, 1), (9000, 0), (9096, 0), (9167, 0), (9193, 10),
    (9208, 2), (9410, 0), (9642, 1), (9654, 0), (9664, 0), (9723, 3), (9728, 5), (9735, 11), (9748, 113), (9872, 117), (9992, 10), (10004, 0),
    (10006, 0), (10013, 0), (10017, 0), (10024, 0), (10035, 1), (10052, 0), (10055, 0), (10060, 0), (10062, 0), (10067, 2), (10071, 0), (10083, 4),
    (10133, 2), (10145, 0), (10160, 0), (10175, 0), (10548, 1), (11013, 2), (11035, 1), (11088, 0), (11093, 0), (12336, 0), (12349, 0), (12951, 0),
    (12953, 0), (126976, 255), (127245, 2), (127279, 0), (127340, 5), (127358, 1), (127374, 0), (127377, 9), (127405, 56), (127489, 14), (127514, 0),
    (127535, 0), (127538, 8), (127548, 3), (127561, 433), (128000, 317), (128326, 265), (128640, 127), (128884, 11), (128981, 42), (129036, 3),
    (129096, 7), (129114, 5), (129160, 7), (129198, 81), (129292, 46), (129340, 9), (129351, 440), (130048, 1021)]),
  (.spacing, #[
    (2307, 0), (2363, 0), (2366, 2), (2377, 3), (2382, 1), (2434, 1), (2495, 1), (2503, 1), (2507, 1), (2563, 0), (2622, 2), (2691, 0), (2750, 2),
    (2761, 0), (2763, 1), (2818, 1), (2880, 0), (2887, 1), (2891, 1), (3007, 0), (3009, 1), (3014, 2), (3018, 2), (3073, 2), (3137, 3), (3202, 1),
    (3262, 0), (3265, 0), (3267, 1), (3315, 0), (3330, 1), (3391, 1), (3398, 2), (3402, 2), (3458, 1), (3536, 1), (3544, 6), (3570, 1), (3635, 0),
    (3763, 0), (3902, 1), (3967, 0), (4145, 0), (4155, 1), (4182, 1), (4228, 0), (6070, 0), (6078, 7), (6087, 1), (6435, 3), (6441, 2), (6448, 1),
    (6451, 5), (6681, 1), (6741, 0), (6743, 0), (6765, 5), (6916, 0), (6974, 3), (7042, 0), (7073, 0), (7078, 1), (7143, 0), (7146, 2), (7150, 0),
    (7204, 7), (7220, 1), (7393, 0), (7415, 0), (43043, 1), (43047, 0), (43136, 1), (43188, 15), (43346, 0), (43395, 0), (43444, 1), (43450, 1),
    (43454, 1), (43567, 1), (43571, 1), (43597, 0), (43755, 0), (43758, 1), (43765, 0), (44003, 1), (44006, 1), (44009, 1), (44012, 0), (69632, 0),
    (69634, 0), (69762, 0), (69808, 2), (69815, 1), (69932, 0), (69957, 1), (70018, 0), (70067, 2), (70079, 0), (70094, 0), (70188, 2), (70194, 1),
    (70368, 2), (70402, 1), (70463, 0), (70465, 3), (70471, 1), (70475, 1), (70498, 1), (70585, 1), (70602, 0), (70604, 1), (70709, 2), (70720, 1),
    (70725, 0), (70833, 1), (70841, 0), (70843, 1), (70846, 0), (70849, 0), (71088, 1), (71096, 3), (71102, 0), (71216, 2), (71227, 1), (71230, 0),
    (71340, 0), (71342, 1), (71454, 0), (71462, 0), (71724, 2), (71736, 0), (71985, 4), (71991, 1), (72000, 0), (72002, 0), (72145, 2), (72156, 3),
    (72164, 0), (72249, 0), (72279, 1), (72343, 0), (72751, 0), (72766, 0), (72873, 0), (72881, 0), (72884, 0), (73098, 4), (73107, 1), (73110, 0),
    (73461, 1), (73475, 0), (73524, 1), (73534, 1), (90410, 2), (94033, 54)]),
  (.extend, #[
    (768, 111), (1155, 6), (1425, 44), (1471, 0), (1473, 1), (1476, 1), (1479, 0), (1552, 10), (1611, 20), (1648, 0), (1750, 6), (1759, 5),
    (1767, 1), (1770, 3), (1809, 0), (1840, 26), (1958, 10), (2027, 8), (2045, 0), (2070, 3), (2075, 8), (2085, 2), (2089, 4), (2137, 2), (2199, 8),
    (2250, 23), (2275, 31), (2362, 0), (2364, 0), (2369, 7), (2385, 6), (2402, 1), (2433, 0), (2492, 0), (2494, 0), (2497, 3), (2519, 0), (2530, 1),
    (2558, 0), (2561, 1), (2620, 0), (2625, 1), (2631, 1), (2635, 2), (2641, 0), (2672, 1), (2677, 0), (2689, 1), (2748, 0), (2753, 4), (2759, 1),
    (2786, 1), (2810, 5), (2817, 0), (2876, 0), (2878, 1), (2881, 3), (2901, 2), (2914, 1), (2946, 0), (3006, 0), (3008, 0), (3021, 0), (3031, 0),
    (3072, 0), (3076, 0), (3132, 0), (3134, 2), (3142, 2), (3146, 2), (3157, 1), (3170, 1), (3201, 0), (3260, 0), (3263, 1), (3266, 0), (3270, 2),
    (3274, 3), (3285, 1), (3298, 1), (3328, 1), (3387, 1), (3390, 0), (3393, 3), (3415, 0), (3426, 1), (3457, 0), (3530, 0), (3535, 0), (3538, 2),
    (3542, 0), (3551, 0), (3633, 0), (3636, 6), (3655, 7), (3761, 0), (3764, 8), (3784, 6), (3864, 1), (3893, 0), (3895, 0), (3897, 0), (3953, 13),
    (3968, 4), (3974, 1), (3981, 10), (3993, 35), (4038, 0), (4141, 3), (4146, 5), (4153, 1), (4157, 1), (4184, 1), (4190, 2), (4209, 3), (4226, 0),
    (4229, 1), (4237, 0), (4253, 0), (4957, 2), (5906, 3), (5938, 2), (5970, 1), (6002, 1), (6068, 1), (6071, 6), (6086, 0), (6089, 10), (6109, 0),
    (6155, 2), (6159, 0), (6277, 1), (6313, 0), (6432, 2), (6439, 1), (6450, 0), (6457, 2), (6679, 1), (6683, 0), (6742, 0), (6744, 6), (6752, 0),
    (6754, 0), (6757, 7), (6771, 9), (6783, 0), (6832, 30), (6912, 3), (6964, 9), (6978, 2), (7019, 8), (7040, 1), (7074, 3), (7080, 5), (7142, 0),
    (7144, 1), (7149, 0), (7151, 4), (7212, 7), (7222, 1), (7376, 2), (7380, 12), (7394, 6), (7405, 0), (7412, 0), (7416, 1), (7616, 63), (8204, 0),
    (8400, 32), (11503, 2), (11647, 0), (11744, 31), (12330, 5), (12441, 1), (42607, 3), (42612, 9), (42654, 1), (42736, 1), (43010, 0), (43014, 0),
    (43019, 0), (43045, 1), (43052, 0), (43204, 1), (43232, 17), (43263, 0), (43302, 7), (43335, 10), (43347, 0), (43392, 2), (43443, 0), (43446, 3),
    (43452, 1), (43456, 0), (43493, 0), (43561, 5), (43569, 1), (43573, 1), (43587, 0), (43596, 0), (43644, 0), (43696, 0), (43698, 2), (43703, 1),
    (43710, 1), (43713, 0), (43756, 1), (43766, 0), (44005, 0), (44008, 0), (44013, 0), (64286, 0), (65024, 15), (65056, 15), (65438, 1), (66045, 0),
    (66272, 0), (66422, 4), (68097, 2), (68101, 1), (68108, 3), (68152, 2), (68159, 0), (68325, 1), (68900, 3), (68969, 4), (69291, 1), (69372, 3),
    (69446, 10), (69506, 3), (69633, 0), (69688, 14), (69744, 0), (69747, 1), (69759, 2), (69811, 3), (69817, 1), (69826, 0), (69888, 2), (69927, 4),
    (69933, 7), (70003, 0), (70016, 1), (70070, 8), (70080, 0), (70089, 3), (70095, 0), (70191, 2), (70196, 3), (70206, 0), (70209, 0), (70367, 0),
    (70371, 7), (70400, 1), (70459, 1), (70462, 0), (70464, 0), (70477, 0), (70487, 0), (70502, 6), (70512, 4), (70584, 0), (70587, 5), (70594, 0),
    (70597, 0), (70599, 2), (70606, 2), (70610, 0), (70625, 1), (70712, 7), (70722, 2), (70726, 0), (70750, 0), (70832, 0), (70835, 5), (70842, 0),
    (70845, 0), (70847, 1), (70850, 1), (71087, 0), (71090, 3), (71100, 1), (71103, 1), (71132, 1), (71219, 7), (71229, 0), (71231, 1), (71339, 0),
    (71341, 0), (71344, 7), (71453, 0), (71455, 0), (71458, 3), (71463, 4), (71727, 8), (71737, 1), (71984, 0), (71995, 3), (72003, 0), (72148, 3),
    (72154, 1), (72160, 0), (72193, 9), (72243, 5), (72251, 3), (72263, 0), (72273, 5), (72281, 2), (72330, 12), (72344, 1), (72752, 6), (72760, 5),
    (72767, 0), (72850, 21), (72874, 6), (72882, 1), (72885, 1), (73009, 5), (73018, 0), (73020, 1), (73023, 6), (73031, 0), (73104, 1), (73109, 0),
    (73111, 0), (73459, 1), (73472, 1), (73526, 4), (73536, 2), (73562, 0), (78912, 0), (78919, 14), (90398, 11), (90413, 2), (92912, 4), (92976, 6),
    (94031, 0), (94095, 3), (94180, 0), (94192, 1), (113821, 1), (118528, 45), (118576, 22), (119141, 4), (119149, 5), (119163, 7), (119173, 6),
    (119210, 3), (119362, 2), (121344, 54), (121403, 49), (121461, 0), (121476, 0), (121499, 4), (121505, 14), (122880, 6), (122888, 16),
    (122907, 6), (122915, 1), (122918, 4), (123023, 0), (123184, 6), (123566, 0), (123628, 3), (124140, 3), (124398, 1), (125136, 6), (125252, 6),
    (127995, 4), (917536, 95), (917760, 239)])]

/-- The class of the codepoint `c`. -/
def clusterClass (c : Char) : ClusterClass :=
  let n := c.toNat
  if 32 ≤ n && n < 127 then .other
  else if 0xAC00 ≤ n && n < 0xD7A4 then (if (n - 0xAC00) % 28 == 0 then .syllableOpen else .syllable)
  else ((clusterRanges.find? fun (_, rs) => rs.any fun (first, more) => first ≤ n && n ≤ first + more).map
    (·.1)).getD .other

/-- What the codepoints of a cluster so far say about the next one: the class
of the last one, whether an odd number of flags ends them, whether they end
in a picture and what extends it, a joiner last when `joined`, and
whether they end in a consonant with what extends it, a linker among it when
`linked`. -/
structure ClusterEnd where
  kind : ClusterClass
  oddFlags : Bool
  picture : Bool
  joined : Bool
  consonant : Bool
  linked : Bool

/-- Whether the codepoint `c` of the class `k` belongs to the cluster that
ends as `e` says. -/
def ClusterEnd.takes (e : ClusterEnd) (c : Char) (k : ClusterClass) : Bool :=
  match e.kind, k with
  | .carriage, _ => c == '\n'
  | .control, _ | _, .control | _, .carriage => false
  | _, .extend | _, .linker | _, .joiner | _, .spacing | .prepend, _ => true
  | .lead, .lead | .lead, .vowel | .lead, .syllableOpen | .lead, .syllable => true
  | .vowel, .vowel | .vowel, .tail | .syllableOpen, .vowel | .syllableOpen, .tail => true
  | .tail, .tail | .syllable, .tail => true
  | .flag, .flag => e.oddFlags
  | _, .picture => e.joined
  | _, .consonant => e.linked
  | _, _ => false

/-- The end of a cluster once a codepoint of the class `k` is added to
one that ends as `e` says, or begins one. -/
def ClusterEnd.add (e : Option ClusterEnd) (k : ClusterClass) : ClusterEnd :=
  let widens := k == .extend || k == .linker
  let held (f : ClusterEnd → Bool) := e.any f
  { kind := k
    oddFlags := k == .flag && !held (·.oddFlags)
    picture := k == .picture || (widens || k == .joiner) && held (·.picture)
    joined := k == .joiner && held (·.picture)
    consonant := k == .consonant || (widens || k == .joiner) && held (·.consonant)
    linked := k == .linker && held (·.consonant) || (widens || k == .joiner) && held (·.linked) }

/-- The clusters of the codepoints `cs`, after `done`, the clusters before them
in reverse, and `open`, the codepoints of the last one in reverse, which ends
as `e` says. -/
def clustersFrom (done : List (List Char)) («open» : List Char) (e : Option ClusterEnd) :
    List Char → List (List Char)
  | [] => (if «open».isEmpty then done else «open».reverse :: done).reverse
  | c :: cs =>
    let k := clusterClass c
    if e.any (·.takes c k) then clustersFrom done (c :: «open») (some (.add e k)) cs
    else clustersFrom (if «open».isEmpty then done else «open».reverse :: done) [c] (some (.add none k)) cs

/-- The grapheme clusters of `text`, in order. -/
def graphemes (text : String) : List String :=
  (clustersFrom [] [] none text.toList).map String.ofList

end MojoGrimoire.Core
