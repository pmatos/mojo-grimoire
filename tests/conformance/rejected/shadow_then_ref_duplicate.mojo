def main():
    var x = 1
    if True:
        var x = 2
        print(x)
        ref x = x
    print(x)
