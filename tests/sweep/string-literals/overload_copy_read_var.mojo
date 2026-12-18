def f(x: String):
    print("read")

def f(var x: String):
    print("var")

def main():
    var c = "a".copy()
    f(c)
