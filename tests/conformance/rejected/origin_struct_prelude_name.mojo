struct Dict(Movable):
    var x: Int

def same(a: Int) -> ref [a] Int:
    return a

def main():
    var x = 1
    ref r = same(x)
    print(r)
