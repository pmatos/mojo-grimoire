def f(c: Bool):
    var x: Int
    var y = 1
    if c:
        x = 5
    print(x if c else y)


def main():
    f(True)
    print("--")
    f(False)
