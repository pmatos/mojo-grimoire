def take(var a: String):
    print("take", a)


def f() -> String:
    var x: String = String("s1")
    try:
        print("try")
        return x^
    finally:
        print("fin")
        take(x^)


def main():
    var g = f()
    print("got", g)
    print("end")
