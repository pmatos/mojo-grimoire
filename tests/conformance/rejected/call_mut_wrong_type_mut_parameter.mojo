def mu(mut a: Int):
    a += 1

def g(mut b: Bool):
    mu(b)

def main():
    var b = True
    g(b)
    print(b)
