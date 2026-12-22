def take(var a: Int):
    print("take", a)


def f(var x: Int) -> Int:
    try:
        print("try")
        return x^
    finally:
        print("fin")
        take(x^)


def main():
    var g = f(1)
    print("got", g)
    print("end")
