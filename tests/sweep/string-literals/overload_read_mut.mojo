def f(x: String, y: Int):
    print("A")

def f(var x: String, mut y: Int):
    print("B")

def main():
    var n = 1
    f("a", n)
