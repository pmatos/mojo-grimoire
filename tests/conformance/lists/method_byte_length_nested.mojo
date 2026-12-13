def main():
    var m: List[List[Int]] = [[1], [2, 3]]
    var b: List[List[Bool]] = [[True]]
    var a: List[Array[Bool, 3]] = [[True, True, False]]
    var w: List[Array[Int, 3]] = [[1, 2, 3]]
    var z: List[Array[Int, 0]] = [[], []]
    var n: List[Array[List[Int], 2]] = [[[1], []]]
    var p: List[Array[Array[Bool, 3], 2]] = [[[True, True, True], [False, False, False]]]
    var arr: Array[List[Int], 2] = [[1], [2, 3]]
    print(m.byte_length(), m[1].byte_length(), b.byte_length())
    print(a.byte_length(), w.byte_length(), z.byte_length())
    print(n.byte_length(), p.byte_length(), arr[1].byte_length())
