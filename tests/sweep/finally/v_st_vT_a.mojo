def f(var x: String) -> String:
    try:
        print("try")
        return x^
    finally:
        print("fin")
        x = String("s9")
        print("read", x)


def main():
    var g = f(String("s1"))
    print("got", g)
    print("end")
