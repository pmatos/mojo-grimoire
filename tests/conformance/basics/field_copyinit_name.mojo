@fieldwise_init
struct S(Copyable):
    var __copyinit__: Int

def main():
    var s = S(1)
    print(s.__copyinit__)
