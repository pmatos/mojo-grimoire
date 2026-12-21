# An integer literal converts to each number type at the same cost, so it
# picks neither overload.
def f(x: Int8):
    print("Int8", x)


def f(x: Int16):
    print("Int16", x)


def main():
    f(5)
