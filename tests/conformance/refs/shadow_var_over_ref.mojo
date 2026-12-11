def main():
    var a = 1
    ref r = a
    if True:
        var r = 3
        r += 1
        print("in", r)
    r = 9
    print("out", r, a)
