def f(s: String):
    print("S", s)

def f(s: Bool):
    print("B", s)

def main():
    var c = "a".copy()
    f(c)
