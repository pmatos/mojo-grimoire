def main():
    var x = 1
    def f() {imm x}:
        print(x)
    def g():
        f()
    g()
