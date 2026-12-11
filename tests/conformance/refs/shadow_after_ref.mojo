def main():
    var x = 1
    if True:
        ref r = x
        var x = 5
        r = 7
        print("in", x)
    print("out", x)
