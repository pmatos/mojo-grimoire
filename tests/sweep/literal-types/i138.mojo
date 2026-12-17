def main():
    var ys: List[Int] = [1, 2]
    var a = List[List[Int]]([ys.copy(), [3]])
    var b = List[List[Int]]([List[Int](), [3]])
    var c = List[List[Int]]([ys.copy(), []])
    var zs: List[Int] = [4]
    var d = List[List[Int]]([zs^, [3]])
    print(a, b, c, d)
