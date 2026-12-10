def main():
    var xs: List[Int] = [1, 2, 2]
    print(xs.count(xs.pop()), len(xs))
    var ls: List[List[Int]] = [[1], [2]]
    ls.insert(0, ls.pop())
    print(len(ls), ls[0][0], ls[1][0])
