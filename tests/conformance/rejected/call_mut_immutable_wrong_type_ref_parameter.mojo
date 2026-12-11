def mu(mut a: Int):
    a += 1

def g(ref b: Bool):
    mu(b)

def main():
    var x = True
    g(x)
