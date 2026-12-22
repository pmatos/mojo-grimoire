def take(var a: String):
    print("take", a)


def f(var x: String) -> String:
    try:
        print("try")
        return x^
    finally:
        print("fin")
        take(x^)


def main():
    var g = f(String("s1"))
    print("got", g)
    print("end")
