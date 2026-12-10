def f(r: R, x: Int) -> ref [x] Int:
    return x

@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int

def main():
    print(1)
