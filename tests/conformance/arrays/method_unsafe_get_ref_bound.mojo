def main():
    var a = [0, 5, 0]
    var i = 1
    ref r = a.unsafe_get(i)
    r = 7
    print(a[1])
