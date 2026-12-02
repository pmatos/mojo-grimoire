def main():
    var x = 2
    var z = 0
    print(x and z, z and x, x or z, z or x)
    print(x and 3, 0 or x, 1 and 2, 0 or 5)
    print(not x, not z, not 0, not 1)
    var n = -1
    print(not n, n and 9)
    var r = x and z
    r += 5
    print(r)
    var q = z or x
    print(q + 1)
    print(x and z or x, (x or z) and (z or x))
    print(not x and z, not (x and z))
    print((x and 1) == 1, (x or 0) + 10)
    x = x and z
    print(x)
    z = x or 7
    print(z)
    z += z and 3
    print(z)
