def main():
    var xs: List[Int] = [1, 2, 3]
    var ys: List[Int] = [7]
    ys.insert(0, xs.pop())
    print(len(xs), ys[0], ys[1])
    var zs: List[Int] = [1, 0]
    zs.insert(zs.pop(), 5)
    print(len(zs), zs[0], zs[1])
    zs.insert(zs.__len__(), zs.__getitem__(0))
    print(len(zs), zs[2])
