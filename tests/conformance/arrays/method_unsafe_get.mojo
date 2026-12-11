def main():
    var a = [1, 2, 3]
    var i = 2
    print(a.unsafe_get(0), a.unsafe_get(i), a.unsafe_get(1 + 0))
    ref r = a.unsafe_get(2)
    r = 7
    print(a[2])
