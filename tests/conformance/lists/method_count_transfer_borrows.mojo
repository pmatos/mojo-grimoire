def main():
    var ls: List[List[Int]] = [[1], [2]]
    var ys: List[Int] = [2]
    print(ls.count(ys^), ls.__contains__(ys^))
    print(len(ys))
    var i = 0
    while i < 2:
        print(ls.__contains__(ys^))
        i += 1
