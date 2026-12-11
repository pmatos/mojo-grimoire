def main():
    var a = [10, 20, 30]
    var b = [False, True]
    var c = [[1, 2], [3, 4]]
    var i = 0
    while i < a.__len__():
        if b.__getitem__(i % 2):
            print(a.__getitem__(i))
        i += 1
    print(c[0].__getitem__(1), a.__getitem__(1 + 1), a.__getitem__(i - 3))
