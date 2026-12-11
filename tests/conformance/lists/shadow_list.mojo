def main():
    var l: List[Int] = [1, 2]
    if True:
        var l = List[Int]()
        l.append(3)
        print("in", len(l))
    print("out", len(l))
