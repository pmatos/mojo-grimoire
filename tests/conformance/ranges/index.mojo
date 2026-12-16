def main():
    var a = range(5)
    var b = range(2, 8)
    var c = range(11, -2, -3)
    print(a[1], b[2], c[3])
    print(a.__getitem__(3), b.__getitem__(1), c.__getitem__(0))
    print(a[1].copy(), b[2]^, c[3][0])
    var fresh = c.__iter__()
    fresh.idx = 1
    print(List[Int](c), List[Int](fresh), fresh.idx)
