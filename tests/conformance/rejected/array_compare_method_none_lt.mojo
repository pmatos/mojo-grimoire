def f():
    pass


def main():
    var a = [f()]
    var b = [f()]
    print(a.__lt__(b))
