def main():
    var x = 1
    if True:
        var x = 10
        x += 1
        print("in", x)
    x += 5
    print("out", x)
