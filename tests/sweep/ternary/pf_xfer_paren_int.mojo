def f(c: Bool):
    var x = 1
    var y = 2
    var z = (x if c else y)^
    print(z)


def main():
    f(True)
    print("--")
    f(False)
