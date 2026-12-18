def f(mut x: String):
    print("mut")

def f(x: Int):
    print("int")

def main():
    var c = "a".copy()
    f(c)
