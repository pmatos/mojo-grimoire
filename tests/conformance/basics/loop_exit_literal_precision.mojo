def main():
    var i = 0
    var t = 0
    while i < 4:
        i += 1
        if i == 2:
            continue
        t += 4611686018427387904 // 1152921504606846976 + i
    print(t)
