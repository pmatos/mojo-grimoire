def main():
    var a = [1, 2]
    var b = [3, 4, 5]
    var c = a^.concat(b^)
    print(c.__len__(), c[0], c[4])
    var d: Array[Int, 6] = c^.concat([6])
    print(d[5], len(d))
    var e = [[1], [2]]
    var f = e^.concat([[3]])
    print(len(f), f[2][0])
    var g = [True]
    var h = g^.concat([])
    print(len(h), h[0])
