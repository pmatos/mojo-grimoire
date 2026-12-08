@fieldwise_init
struct S(ImplicitlyCopyable):
    var copy: Int

def main():
    var s = S(1)
    var t = s
    print(t.copy)
