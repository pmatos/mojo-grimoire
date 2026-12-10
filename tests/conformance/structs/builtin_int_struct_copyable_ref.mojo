@fieldwise_init
struct Int(ImplicitlyCopyable):
    var b: Bool
def same(a: Int) -> ref [a] Int:
    return a
def main():
    var x = Int(True)
    var y = same(x)
    print(y.b)
